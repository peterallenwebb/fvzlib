#!/usr/bin/env python3
"""Deflate streams built by a program, for the differential test.

The streams that zlib's compressor makes of the short data of
spec/format/DeflateVectors.v, and the cases written by hand, leave two
kinds of gap, and each stream here is built for one gap and says which.

  * Parts of zlib's inflate code that no input reached.
    tools/coverage_inflate.py measured which.
  * Parts of the reference decoders that could be wrong with no input
    showing it.  tools/check_model_mutants.py found which: rows of the
    tables of lengths and distances that no input used, among others.

docs/history/milestone-2.md has both lists, under 2026-12-05.

A stream is a list of blocks.  A block is one of

    ("stored", data)
    ("fixed", items)
    ("dynamic", lengths of the literal and length code,
                lengths of the distance code, items)
    ("dynamic", the same three, lengths of the code length code)

and an item is a byte, for a literal, or (length, distance), for a copy.
The last block is marked as the last.  A dynamic block writes every code
length out, with no repeats.  If it gives no code length code, the code
for a length is the length in four bits.

The data a stream stands for is worked out here from the same list, by
copying bytes as RFC 1951 says, and by no decoder.  The test then
requires of zlib, of puff and of the reference decoders that each decodes
the stream to that data.

A stream may also name ways of cutting it: the sizes of the pieces of
input and of the pieces of room for output that zlib's inflate() is to be
given.  Those are chosen so that zlib has a given amount in its window
when it meets a given copy.  tests/differential/deflate_cases.c says how
the sizes are used.

This is not the generator written from the relation that the
specification of Milestone 2 asks for.  It is a few streams made on
purpose.

Run it to list the streams:

    python3 -B tools/deflate_built.py
"""
import dataclasses

WINDOW = 32768      # zlib's window, for the calls the test makes
STORED_MOST = 65535

LENGTH_BASE = (3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35,
               43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258)
LENGTH_EXTRA = (0,) * 8 + (1,) * 4 + (2,) * 4 + (3,) * 4 + (4,) * 4 \
    + (5,) * 4 + (0,)
DISTANCE_BASE = (1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193,
                 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145,
                 8193, 12289, 16385, 24577)
DISTANCE_EXTRA = (0, 0, 0, 0) + tuple(n for n in range(1, 14) for _ in "ab")
ORDER = (16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15)
FIXED_LITERAL = (8,) * 144 + (9,) * 112 + (7,) * 24 + (8,) * 8
FIXED_DISTANCE = (5,) * 30
END = 256


class Failed(Exception):
    pass


@dataclasses.dataclass
class Built:
    name: str
    why: str            # the part of zlib it is for
    blocks: list
    cuts: tuple = ()    # ((sizes of input, sizes of room), ...)
    wrap: bool = False  # also given as a zlib stream

    @property
    def input(self):
        return stream(self.blocks)

    @property
    def data(self):
        return data_of(self.blocks)


# ---- writing bits ---------------------------------------------------------

class Bits:
    def __init__(self):
        self.bits = []

    def number(self, value, width):
        """A number in `width` bits, least significant bit first."""
        if not 0 <= value < 1 << width:
            raise Failed(f"{value} does not fit in {width} bits")
        self.bits += [value >> i & 1 for i in range(width)]

    def code(self, pair):
        """A Huffman code, most significant bit first."""
        code, length = pair
        self.bits += [code >> i & 1 for i in reversed(range(length))]

    def fill(self):
        """Zeros up to the next whole byte."""
        self.bits += [0] * (-len(self.bits) % 8)

    def bytes(self):
        self.fill()
        return bytes(sum(bit << i for i, bit in enumerate(self.bits[at:at + 8]))
                     for at in range(0, len(self.bits), 8))


def codes_of(lengths):
    """The codes of RFC 1951 section 3.2.2 for these lengths:
    symbol -> (code, length)."""
    count = [0] * 16
    for length in lengths:
        count[length] += 1
    count[0] = 0
    code, first = 0, [0] * 16
    for bits in range(1, 16):
        code = (code + count[bits - 1]) << 1
        first[bits] = code
    codes = {}
    for symbol, length in enumerate(lengths):
        if length:
            codes[symbol] = (first[length], length)
            first[length] += 1
    return codes


def full(lengths):
    """Whether the lengths make a code with no code left over."""
    return sum(2 ** (15 - length) for length in lengths if length) == 2 ** 15


def place(value, bases):
    return max(i for i, base in enumerate(bases) if base <= value)


def items(bits, block, literal, distance):
    for item in block:
        if isinstance(item, int):
            bits.code(literal[item])
            continue
        length, back = item
        if not 3 <= length <= 258 or not 1 <= back <= WINDOW:
            raise Failed(f"no copy of {length} from {back} back")
        at = place(length, LENGTH_BASE)
        bits.code(literal[257 + at])
        bits.number(length - LENGTH_BASE[at], LENGTH_EXTRA[at])
        at = place(back, DISTANCE_BASE)
        bits.code(distance[at])
        bits.number(back - DISTANCE_BASE[at], DISTANCE_EXTRA[at])
    bits.code(literal[END])


def stream(blocks):
    """The bytes of the stream."""
    bits = Bits()
    for n, block in enumerate(blocks):
        bits.number(n == len(blocks) - 1, 1)
        if block[0] == "stored":
            data = block[1]
            if len(data) > STORED_MOST:
                raise Failed("too much for one stored block")
            bits.number(0, 2)
            bits.fill()
            bits.number(len(data), 16)
            bits.number(len(data) ^ 0xffff, 16)
            for byte in data:
                bits.number(byte, 8)
        elif block[0] == "fixed":
            bits.number(1, 2)
            items(bits, block[1], codes_of(FIXED_LITERAL),
                  codes_of(FIXED_DISTANCE))
        elif block[0] == "dynamic":
            _, literal, distance, inside = block[:4]
            if not (257 <= len(literal) <= 286 and 1 <= len(distance) <= 30
                    and full(literal) and full(distance)):
                raise Failed("the lengths do not make two full codes")
            # The code length code.  If none is given: four bits for each
            # of 0 to 15, and no code for 16, 17 and 18, so that the code
            # for the length n is n in four bits.
            given = (block[4] if len(block) > 4
                     else [4] * 16 + [0] * 3)
            if (len(given) != len(ORDER) or max(given) > 7
                    or sum(2 ** (7 - n) for n in given if n) != 2 ** 7):
                raise Failed("the lengths do not make a full code length "
                             "code")
            lengths = codes_of(given)
            bits.number(2, 2)
            bits.number(len(literal) - 257, 5)
            bits.number(len(distance) - 1, 5)
            bits.number(len(ORDER) - 4, 4)
            for symbol in ORDER:
                bits.number(given[symbol], 3)
            for length in tuple(literal) + tuple(distance):
                if length not in lengths:
                    raise Failed(f"the code length code has no code for "
                                 f"{length}")
                bits.code(lengths[length])
            items(bits, inside, codes_of(literal), codes_of(distance))
        else:
            raise Failed(f"no block of kind {block[0]}")
    return bits.bytes()


def data_of(blocks):
    """The data the stream stands for."""
    out = bytearray()
    for block in blocks:
        if block[0] == "stored":
            out += block[1]
            continue
        for item in block[1 if block[0] == "fixed" else 3]:
            if isinstance(item, int):
                out.append(item)
                continue
            length, back = item
            if back > len(out):
                raise Failed("a copy from before the data")
            for _ in range(length):
                out.append(out[-back])
    return bytes(out)


def noise(count, seed):
    """Bytes with no pattern, the same every time."""
    out, x = bytearray(), seed
    for _ in range(count):
        x = (x * 1103515245 + 12345) % 2 ** 31
        out.append(x >> 16 & 255)
    return bytes(out)


# ---- the streams ----------------------------------------------------------

# After the copies of interest come literals.  zlib's inflate_fast() stops
# when fewer than six bytes of input are left, and inflate() does the rest
# itself, so a copy has to have that many bytes after it to be met in
# inflate_fast().
TAIL = list(b"the end of it")


def stored_then(count, seed, block):
    """A stored block of noise, and then a fixed block with these
    items."""
    return [("stored", noise(count, seed)), ("fixed", block + TAIL)]


def longest_codes():
    """Codes of 15 bits for a length with five more bits and for a
    distance with thirteen more bits."""
    literal = [0] * 286
    for n in range(14):
        literal[97 + n] = n + 1         # 97 has a code of one bit
    literal[END] = literal[282] = 15    # 282: lengths 163 to 194
    distance = [0] * 30
    for n in range(14):
        distance[n] = n + 1
    distance[28] = distance[29] = 15    # 28: distances 16385 to 24576
    inside = []
    for n in range(16):
        # How many bits zlib holds when it meets the length changes with
        # the number of one-bit literals before it.
        inside += [97] * (n + 1) + [(166, 16392)]
    inside += [97] * 64
    return [("stored", noise(16400, 4)), ("dynamic", literal, distance,
                                           inside)]


def every_length():
    """Each row of the table of lengths, by its smallest value and by its
    largest, as RFC 1951 has it.  The rows are in order, so a mutant that
    moves a row's edge gives another length."""
    inside = list(noise(24, 5))
    for at, (first, extra) in enumerate(zip(LENGTH_BASE, LENGTH_EXTRA)):
        last = first + 2 ** extra - 1
        if first == 227:
            last = 257          # code 284: reading note R4
        for length in (first, last):
            inside += [(length, 5 + at % 7), 33 + at]
    return [("fixed", inside + TAIL)]


def copied(out, length, back):
    """The bytes that a copy adds to `out`."""
    grown = bytearray(out)
    for _ in range(length):
        grown.append(grown[-back])
    return bytes(grown[len(out):])


def every_distance():
    """Each row of the table of distances, by its smallest value and by
    its largest.  The data before a copy has no pattern, so a copy from
    one byte nearer or further gives other bytes, which is checked.  Two
    literals come between copies to keep it so."""
    stored = noise(WINDOW - 4, 6)
    between = noise(4 * len(DISTANCE_BASE), 7)
    inside, out = [], bytearray(stored)
    for at, (first, extra) in enumerate(zip(DISTANCE_BASE, DISTANCE_EXTRA)):
        for back in (first, first + 2 ** extra - 1):
            two = [between[len(inside) % len(between)],
                   between[(len(inside) + 1) % len(between)]]
            inside += two
            out += bytes(two)
            if back > len(out):
                raise Failed(f"no {back} bytes to go back over")
            for other in (back - 1, back + 1):
                if (1 <= other <= len(out)
                        and copied(out, 3, other) == copied(out, 3, back)):
                    raise Failed(f"a copy from {back} back and one from "
                                 f"{other} give the same bytes")
            inside.append((3, back))
            out += copied(out, 3, back)
    return [("stored", stored), ("fixed", inside + TAIL)]


def seven_bit_lengths():
    """A dynamic block whose code length code has codes of every length
    from one bit to seven, and uses each."""
    given = [0] * len(ORDER)
    for n in range(7):
        given[n] = n + 1        # the length n has a code of n + 1 bits
    given[7] = 7                # and 7 has the other code of seven bits
    literal = [0] * 258
    for n in range(6):
        literal[97 + n] = n + 1
    literal[END] = literal[257] = 7
    return [("dynamic", literal, [1, 1],
             [97, 98, 99, 100, 101, 102, (3, 2), (3, 1), 97], given)]


def built():
    big = 2 * WINDOW
    return [
        Built("built_window_begun",
              "inffast.c: a copy from the window before it is full, some "
              "of it from the window and the rest from this call's output",
              stored_then(300, 1, [(10, 4), (3, 200)]),
              cuts=(([305, big], [300, big]),)),
        Built("built_window_filled_in_one_call",
              "inflate.c, updatewindow(): one call gives a window's worth "
              "of output or more.  inffast.c: a copy from a window that is "
              "full and begins at its first byte",
              stored_then(WINDOW, 2, [(10, 3), (11, 100)]),
              cuts=(([WINDOW + 5, big], [WINDOW, big]),), wrap=True),
        Built("built_window_wrapped",
              "inflate.c, updatewindow(): output that goes past the end of "
              "the window and on at its start.  inflate.c and inffast.c: "
              "a copy that begins near the end of the window and goes on "
              "at its start, and then in this call's output",
              stored_then(WINDOW + 5, 3,
                          [(20, 10), (4, 55), (5, 32), (3, 31)]),
              cuts=(([WINDOW + 10, big], [WINDOW - 20, 25, big]),)),
        Built("built_longest_codes",
              "inffast.c: more bits are fetched for a length and twice for "
              "a distance, which needs the longest codes",
              longest_codes()),
        Built("built_every_literal",
              "the decoders: each of the 256 literals, in a block of the "
              "fixed codes",
              [("fixed", list(range(256)))]),
        Built("built_every_length",
              "the decoders: each row of the table of lengths, by its "
              "smallest and its largest value",
              every_length()),
        Built("built_every_distance",
              "the decoders: each row of the table of distances, by its "
              "smallest and its largest value",
              every_distance()),
        Built("built_seven_bit_lengths",
              "the decoders: a code length code with codes of every "
              "length up to seven bits",
              seven_bit_lengths()),
    ]


if __name__ == "__main__":
    for b in built():
        print(f"{b.name}: {len(b.input)} bytes of input, {len(b.data)} of "
              f"data\n    {b.why}")
