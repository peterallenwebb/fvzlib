#!/usr/bin/env python3
"""Deflate streams made by following the rules of the relation.

spec/format/Deflate.v says which bytes are a Deflate stream, as rules.
This program makes streams by taking those rules one at a time and
choosing at random wherever a rule leaves a choice: how many blocks and
of which kind (`last_block`, `block_then_more`, `stored_body`,
`fixed_body`, `dynamic_body`), what a stored block holds and what bits
pad it (`stored_block`), which symbols a dynamic block gives codes to and
of what lengths (`full`, `single_code`, `no_code`), how the code lengths
are written, as themselves or with the repeat codes 16, 17 and 18
(`code_lengths`), how many lengths of each kind the block declares
(`dynamic_header`), and which literals and copies it holds
(`literal_byte`, `length_and_distance`, `end_of_block`).  The data a
stream stands for is worked out here from the same choices, and by no
decoder.

It is for the corners that zlib's compressor never comes to: the longest
codes, a distance code with one symbol or with none, the largest counts,
repeats that cross from one code into the other, a copy that reaches back
to the first byte there is, padding that is not zeros.

What is made, by the plan in SCHEDULE:

  valid       A stream under both readings, the RFC's and zlib's.  Every
              decoder has to decode it to the data worked out here.
  cut         Such a stream with its end cut off.  Every decoder has to
              answer that the input is incomplete.
  a rule      A stream in which one rule is broken, at one place, and
              that is as the rules say up to there.  RULES below names
              them.  No decoder may decode it.  zlib has to answer with
              the message of MESSAGES, and our decoders have to answer
              invalid.  The one rule with no message there is the block
              that cannot end: for it no decoder may decode, and no more
              is asked.
  R1a, R1b,   A stream that one reading takes and the other does not, in
  R2, R4      one of the four ways of docs/design/deflate-differences.md.
              The decoders have to differ exactly as that difference
              says.

What this is not.  It is Python that follows the Rocq rules as we read
them.  Nothing derives it from the relation, and nothing proves that it
makes only streams or that it can make every stream.  What ties it down
is the test: if it made a wrong stream, or gave the wrong data for one,
the reference decoder would not answer as the case expects, and the
reference decoder is proven to decode exactly the streams of the
relation.  It also makes nothing large: no stream stands for more than
about MOST_DATA bytes, so no copy reaches back further than that.

Run it to list what it makes:

    python3 -B tools/deflate_generated.py
"""
import dataclasses
import random

import deflate_built as built
from deflate_built import (DISTANCE_BASE, DISTANCE_EXTRA, END, LENGTH_BASE,
                           LENGTH_EXTRA, ORDER)

MOST_DATA = 600     # no more items are added to a stream that has this much
ROUNDS = 8          # times the schedule is gone through

# A rule of the relation, and how the stream breaks it.
RULES = {
    "nlen": "stored_block: NLEN is not the complement of LEN",
    "type3": "block_body: block type 3, for which there is no rule",
    "hlit": "dynamic_header: 287 or 288 literal and length codes",
    "cl-short": "dynamic_header: a code length code with codes left over",
    "cl-over": "dynamic_header: a code length code with too many codes",
    "literal-short": "is_literal_code: a literal and length code with "
                     "codes left over",
    "literal-over": "is_literal_code: a literal and length code with too "
                    "many codes",
    "distance-short": "is_distance_code: a distance code with codes left "
                      "over, and not the single code of one bit",
    "distance-over": "is_distance_code: a distance code with too many "
                     "codes",
    "repeat-first": "code_lengths: code 16 with no length before it",
    "repeat-over": "code_lengths: a repeat that goes past the last length",
    "symbol-286": "length_and_distance: literal and length value 286 or "
                  "287, which the table gives no meaning",
    "distance-30": "length_and_distance: distance code 30 or 31, which "
                   "the table gives no meaning",
    "too-far": "length_and_distance: a distance past the beginning of "
               "the output",
    "no-end": "end_of_block: a block whose code has no code for 256, so "
              "that it cannot end",
}
# What zlib's inflate says of a stream that breaks the rule.  A block that
# cannot end is not here: zlib says so at once, and our decoders read on,
# so what they answer depends on the bytes that follow.
MESSAGES = {
    "nlen": "invalid stored block lengths",
    "type3": "invalid block type",
    "hlit": "too many length or distance symbols",
    "cl-short": "invalid code lengths set",
    "cl-over": "invalid code lengths set",
    "literal-short": "invalid literal/lengths set",
    "literal-over": "invalid literal/lengths set",
    "distance-short": "invalid distances set",
    "distance-over": "invalid distances set",
    "repeat-first": "invalid bit length repeat",
    "repeat-over": "invalid bit length repeat",
    "symbol-286": "invalid literal/length code",
    "distance-30": "invalid distance code",
    "too-far": "invalid distance too far back",
}
DIFFERENCES = {
    "R1a": "a literal and length code that is one code of one bit, for "
           "the end of the block",
    "R1b": "more than one distance code length, all of them zero",
    "R2": "31 or 32 distance codes",
    "R4": "length code 284 with all five extra bits set",
}
SCHEDULE = (["valid"] * 12 + ["cut"] * 2 + list(RULES) + list(DIFFERENCES))

FIXED_LITERAL = built.codes_of(built.FIXED_LITERAL)
FIXED_DISTANCE = built.codes_of((5,) * 32)
EXTRA_OF = {16: 2, 17: 3, 18: 7}


class Failed(Exception):
    pass


@dataclasses.dataclass
class Made:
    name: str
    what: str               # valid, cut, a rule of RULES, or a difference
    shape: str              # the blocks, in a few words
    input: bytes
    kind: str               # decoded, incomplete, invalid, no-stream,
                            # difference
    data: bytes = None      # for decoded and difference
    used: int = None        # for decoded, if not all of the input
    message: str = None     # for invalid: what zlib says
    difference: str = None
    notes: tuple = ()       # the corners it comes to


# ---- choosing -------------------------------------------------------------

def either(rng, chance):
    return rng.random() < chance


def within(rng, low, high):
    """A number from low to high, with the ends more often than the rest:
    the largest counts are corners."""
    if low >= high:
        return low
    return rng.choice([low, high, rng.randint(low, high),
                       rng.randint(low, high)])


def full_lengths(rng, count, most, deep):
    """`count` code lengths, of at most `most` bits, that use up the whole
    space of codes: the lengths of the leaves of a binary tree.  With
    `deep` the deepest leaf is split each time, which gives the longest
    codes."""
    if not 2 <= count <= 2 ** most:
        raise Failed(f"no full code of {count} symbols in {most} bits")
    leaves = [1, 1]
    while len(leaves) < count:
        open_ = [n for n, depth in enumerate(leaves) if depth < most]
        at = (max(open_, key=lambda n: leaves[n]) if deep
              else rng.choice(open_))
        depth = leaves.pop(at)
        leaves += [depth + 1, depth + 1]
    rng.shuffle(leaves)
    return leaves


def space(lengths, most):
    """How much of the space of codes the lengths use, where a full code
    uses 2 ** most."""
    return sum(2 ** (most - n) for n in lengths if n)


def some_of(rng, values, count):
    return sorted(rng.sample(list(values), min(count, len(values))))


# ---- the items of a block of compressed data ------------------------------

def add_items(rng, out, literals, lengths, distances, most_items, notes):
    """Literals and copies, chosen among the symbols that have codes.
    `out` is the data so far and grows.  A copy is written as its two
    symbols and the numbers in their extra bits:
    ("copy", row of the length, extra, row of the distance, extra)."""
    made = []
    for _ in range(most_items):
        if len(out) >= MOST_DATA:
            break
        near = [d for d in distances if DISTANCE_BASE[d] <= len(out)]
        if lengths and near and either(rng, 0.5):
            row = rng.choice(lengths)
            extra = within(rng, 0, 2 ** LENGTH_EXTRA[row] - 1)
            if LENGTH_BASE[row] == 227 and extra == 31:
                extra = 30      # 284 with all bits set is difference R4
            d = rng.choice(near)
            # The furthest back this row can go and there is data for.
            # Half the time that is taken: it is the edge.
            furthest = min(2 ** DISTANCE_EXTRA[d] - 1,
                           len(out) - DISTANCE_BASE[d])
            back = furthest if either(rng, 0.5) else rng.randint(0, furthest)
            made.append(("copy", row, extra, d, back))
            if DISTANCE_BASE[d] + back == len(out):
                notes.add("a copy from the first byte there is")
            if LENGTH_BASE[row] + extra > DISTANCE_BASE[d] + back:
                notes.add("a copy that overlaps itself")
            out += built.copied(out, LENGTH_BASE[row] + extra,
                                DISTANCE_BASE[d] + back)
        elif literals:
            byte = rng.choice(literals)
            made.append(byte)
            out.append(byte)
        else:
            break
    return made


def write_items(bits, items, literal, distance, end=True):
    for item in items:
        if isinstance(item, int):
            bits.code(literal[item])
        elif item[0] == "copy":
            _, row, extra, d, back = item
            bits.code(literal[257 + row])
            bits.number(extra, LENGTH_EXTRA[row])
            bits.code(distance[d])
            bits.number(back, DISTANCE_EXTRA[d])
        elif item[0] == "symbol":           # a symbol and nothing more
            bits.code(literal[item[1]])
        elif item[0] == "length-then":      # a length, and a distance code
            _, row, extra, d = item
            bits.code(literal[257 + row])
            bits.number(extra, LENGTH_EXTRA[row])
            bits.code(distance[d])
        else:
            raise Failed(f"no item {item[0]}")
    if end:
        bits.code(literal[END])


# ---- blocks ---------------------------------------------------------------

def stored(rng, out, what=None):
    data = bytes(rng.randrange(256)
                 for _ in range(rng.choice([0, 0, 1, 2, 7, 30, 90])))
    out += data
    return {"kind": "stored", "data": data, "pad": rng.getrandbits(7),
            "wrong": 1 << rng.randrange(16) if what == "nlen" else 0,
            "notes": {"a stored block"} | ({"a stored block of no bytes"}
                                           if not data else set())}


def fixed(rng, out, what=None):
    """A block of the fixed codes.  Every literal, every length and every
    distance has a code there."""
    notes = {"a block of the fixed codes"}
    items = add_items(rng, out, range(256), range(29), range(30),
                      rng.choice([0, 1, 3, 8, 20, 40]), notes)
    if what == "symbol-286":
        items.append(("symbol", rng.choice([286, 287])))
    elif what == "distance-30":
        row = rng.randrange(29)
        items.append(("length-then", row,
                      rng.randrange(2 ** LENGTH_EXTRA[row]),
                      rng.choice([30, 31])))
    elif what == "too-far":
        back = len(out) + rng.choice([1, 1, 2, 3, 50])
        d = built.place(back, DISTANCE_BASE)
        items.append(("copy", rng.randrange(8), 0, d,
                      back - DISTANCE_BASE[d]))
    elif what == "R4":
        if not out:
            items.append(97)
            out.append(97)
        d = rng.choice([d for d in range(30) if DISTANCE_BASE[d] <= len(out)])
        back = rng.randint(0, min(2 ** DISTANCE_EXTRA[d] - 1,
                                  len(out) - DISTANCE_BASE[d]))
        items.append(("copy", 27, 31, d, back))
        out += built.copied(out, 258, DISTANCE_BASE[d] + back)
    return {"kind": "fixed", "items": items, "notes": notes,
            "end": what not in ("symbol-286", "distance-30", "too-far")}


def written(rng, lengths):
    """The code lengths as symbols of the code length alphabet, with
    their extra bits: (symbol, extra).  A run may be written with a
    repeat code or length by length, or partly each."""
    symbols, at = [], 0
    while at < len(lengths):
        value, run = lengths[at], 1
        while at + run < len(lengths) and lengths[at + run] == value:
            run += 1
        ways = []
        if at and lengths[at - 1] == value and run >= 3:
            ways.append((16, 3, min(6, run)))
        if value == 0 and run >= 3:
            ways.append((17, 3, min(10, run)))
        if value == 0 and run >= 11:
            ways.append((18, 11, min(138, run)))
        if ways and either(rng, 0.75):
            symbol, least, most = rng.choice(ways)
            count = within(rng, least, most)
            symbols.append((symbol, count - least))
            at += count
        else:
            symbols.append((value, None))
            at += 1
    return symbols


def dynamic(rng, out, what=None):
    """A block of dynamic codes: the codes are chosen first, then what
    the block holds, then how the code lengths are written."""
    notes = {"a block of dynamic codes"}
    # The literal and length code: which symbols have codes.
    literals = some_of(rng, range(256), rng.choice([0, 1, 2, 6, 40, 256]))
    lengths = some_of(rng, range(29), rng.choice([0, 0, 1, 3, 29]))
    if what == "R4":
        lengths = sorted(set(lengths) | {27})
        literals = literals or [97]
    if what == "R1a":
        literals, lengths = [], []
    having = literals + [257 + row for row in lengths]
    if what != "no-end":
        having.append(END)
    while len(having) < (1 if what == "R1a" else
                         3 if what == "literal-over" else 2):
        byte = rng.randrange(256)
        if byte not in literals:
            literals = sorted(literals + [byte])
            having.append(byte)
    count = max(max(having) + 1, 257)
    if either(rng, 0.3):
        count = 286             # the most there can be
    literal = [0] * count
    if what == "R1a":
        literal[END] = 1
    else:
        for symbol, length in zip(having, full_lengths(
                rng, len(having), 15, either(rng, 0.25))):
            literal[symbol] = length

    # The distance code.
    if what == "R1b":
        distances, distance = [], [0] * within(rng, 2, 30)
        lengths = []            # no copies, since no distance has a code
    elif what in ("distance-short", "distance-over") or either(
            rng, 0.7 if lengths or what == "R2" else 0.2):
        least = 3 if what == "distance-over" else 2
        distances = some_of(rng, range(30), rng.choice([least, 4, 12, 30]))
        if 0 not in distances and (what == "R4" or either(rng, 0.8)):
            distances = [0] + distances[1:]     # so that a copy can begin
        distance = [0] * (30 if either(rng, 0.3) else max(distances) + 1)
        for d, length in zip(distances, full_lengths(
                rng, len(distances), 15, either(rng, 0.25))):
            distance[d] = length
    elif lengths or what == "R2" or either(rng, 0.5):
        # One code of one bit: the case RFC 1951 names.
        only = rng.choice([0, 0, 0, 1, 2, rng.randrange(30)])
        if what == "R4":
            only = 0
        distances = [only]
        distance = [0] * (30 if either(rng, 0.3) else only + 1)
        distance[only] = 1
    else:
        distances, distance = [], [0]       # no distance codes at all
    if what == "R2":
        distance += [0] * (rng.choice([31, 32]) - len(distance))
    if what == "hlit":
        literal += [0] * (rng.choice([287, 288]) - len(literal))

    # What the block holds.
    if what == "R1a":
        items = []
    elif what == "R4":
        if 0 not in distances:
            raise Failed("R4 needs distance code 0")
        byte = literals[0]
        items = [byte, ("copy", 27, 31, 0, 0)]
        out.append(byte)
        out += built.copied(out, 258, 1)
    else:
        items = add_items(rng, out, literals, lengths, distances,
                          rng.choice([0, 1, 3, 8, 20, 40]), notes)

    # One length changed, so that a code is not full.
    stop = None
    for name, lens in (("literal", literal), ("distance", distance)):
        if what == f"{name}-short":
            at = rng.choice([n for n, v in enumerate(lens) if 0 < v < 15])
            lens[at] += 1
            stop = "lengths"
        elif what == f"{name}-over":
            at = rng.choice([n for n, v in enumerate(lens) if v > 1])
            lens[at] -= 1
            stop = "lengths"

    # How the code lengths are written.
    every = literal + distance
    if what == "repeat-first":
        symbols, stop = [(16, rng.randrange(4))], "lengths"
    elif what == "repeat-over":
        short = rng.choice([1, 2])      # lengths still to come, and at
        symbols = written(rng, every[:-short])      # least 3 are given
        symbol = rng.choice([16, 17, 18])
        symbols.append((symbol, within(rng, 0, 2 ** EXTRA_OF[symbol] - 1)))
        stop = "lengths"
    else:
        symbols = written(rng, every)

    # The code length code: a full code for the symbols used, and maybe
    # for some that are not.
    used = sorted({symbol for symbol, _ in symbols})
    spare = [s for s in range(19) if s not in used]
    rng.shuffle(spare)
    more = rng.choice([0, 0, 1, 3])
    least = 3 if what == "cl-over" else 2
    having = used + spare[:max(more, least - len(used))]
    code = [0] * 19
    for symbol, length in zip(having, full_lengths(
            rng, len(having), 7, either(rng, 0.25))):
        code[symbol] = length
    if what == "cl-short":
        code[rng.choice([s for s in having if code[s] < 7])] += 1
        stop = "code"
    elif what == "cl-over":
        code[rng.choice([s for s in having if code[s] > 1])] -= 1
        stop = "code"
    sent = max(4, 1 + max(ORDER.index(s) for s in having))
    sent = within(rng, sent, 19)

    if what == "hlit":
        stop = "lengths"
    for name, lens, most in (("cl", code, 7), ("literal", literal, 15),
                             ("distance", distance, 15)):
        if (what in (f"{name}-short", f"{name}-over")
                and space(lens, most) == 2 ** most):
            raise Failed(f"{what}: the code is full all the same")
    # The corners this block comes to.
    if max(literal + distance) == 15:
        notes.add("a code of 15 bits")
    if max(code) == 7:
        notes.add("a code of 7 bits in the code length code")
    if len(distances) == 1:
        notes.add("a distance code with one symbol")
    if distance == [0]:
        notes.add("no distance code")
    if len(literal) == 286:
        notes.add("286 literal and length codes")
    if len(distance) == 30:
        notes.add("30 distance codes")
    if sent == 19:
        notes.add("19 lengths of the code length code")
    at = 0
    for symbol, extra in symbols:
        count = 1 if extra is None else extra + (11 if symbol == 18 else 3)
        if at < len(literal) < at + count:
            notes.add("a repeat from one code into the other")
        if extra == 2 ** EXTRA_OF.get(symbol, 0) - 1 and symbol > 15:
            notes.add(f"the longest repeat by code {symbol}")
        at += count
    return {"kind": "dynamic", "literal": literal, "distance": distance,
            "items": items, "symbols": symbols, "code": code, "sent": sent,
            "stop": stop, "end": what != "no-end", "notes": notes}


def a_block(rng, out):
    return rng.choice([stored, fixed, fixed, dynamic, dynamic, dynamic])(
        rng, out)


def special(rng, out, what):
    """The block in which a rule is broken, or a difference shows."""
    if what == "nlen":
        return stored(rng, out, what)
    if what == "type3":
        return {"kind": "type3", "notes": set()}
    if what in ("symbol-286", "distance-30", "too-far"):
        return fixed(rng, out, what)
    if what == "R4" and either(rng, 0.5):
        return fixed(rng, out, what)
    return dynamic(rng, out, what)


# ---- writing --------------------------------------------------------------

def write(rng, bits, block, last):
    """Write one block.  Returns whether to stop there: the rest of a
    block is not written after the place where a rule is broken."""
    bits.number(last, 1)
    kind = block["kind"]
    if kind == "type3":
        bits.number(3, 2)
        return True
    if kind == "stored":
        bits.number(0, 2)
        pad = -len(bits.bits) % 8
        bits.number(block["pad"] % 2 ** pad, pad)
        count = len(block["data"])
        bits.number(count, 16)
        bits.number((count ^ 0xffff) ^ block["wrong"], 16)
        for byte in block["data"]:
            bits.number(byte, 8)
        return bool(block["wrong"])
    if kind == "fixed":
        bits.number(1, 2)
        write_items(bits, block["items"], FIXED_LITERAL, FIXED_DISTANCE,
                    block["end"])
        return not block["end"]
    literal, distance = block["literal"], block["distance"]
    bits.number(2, 2)
    bits.number(len(literal) - 257, 5)
    bits.number(len(distance) - 1, 5)
    bits.number(block["sent"] - 4, 4)
    for symbol in ORDER[:block["sent"]]:
        bits.number(block["code"][symbol], 3)
    if block["stop"] == "code":
        return True
    code = built.codes_of(block["code"])
    for symbol, extra in block["symbols"]:
        bits.code(code[symbol])
        if extra is not None:
            bits.number(extra, EXTRA_OF[symbol])
    if block["stop"] == "lengths":
        return True
    write_items(bits, block["items"], built.codes_of(literal),
                built.codes_of(distance), block["end"])
    return not block["end"]


def shape(blocks):
    return " ".join(block["kind"] for block in blocks)


def make(index):
    """The stream with this number.  It is the same every time."""
    rng = random.Random(f"fvzlib generated {index}")
    what = SCHEDULE[index % len(SCHEDULE)]
    name = f"generated_{index}_{what.replace('-', '_')}"
    out, blocks = bytearray(), []
    for _ in range(rng.choice([0, 0, 1, 1, 2])):
        blocks.append(a_block(rng, out))
    if what in ("valid", "cut"):
        blocks.append(a_block(rng, out))
    else:
        blocks.append(special(rng, out, what))
        if what in DIFFERENCES and either(rng, 0.5):
            blocks.append(a_block(rng, out))

    bits = built.Bits()
    for n, block in enumerate(blocks):
        last = n == len(blocks) - 1
        if what in RULES and last:
            last = either(rng, 0.5)     # it makes no difference there
        if write(rng, bits, block, last):
            break
    # Reading note R9: the bits after the last block, up to the end of
    # its byte, may be anything.
    pad = -len(bits.bits) % 8
    bits.number(rng.getrandbits(pad) if pad else 0, pad)
    stream = bits.bytes()

    notes = set().union(*(block["notes"] for block in blocks))
    if len(blocks) > 1:
        notes.add("more than one block")
    notes = tuple(sorted(notes))
    if what == "valid":
        after = bytes(rng.randrange(256)
                      for _ in range(rng.choice([0, 0, 0, 1, 3])))
        return Made(name, what, shape(blocks), stream + after, "decoded",
                    data=bytes(out), used=len(stream), notes=notes)
    if what == "cut":
        return Made(name, what, shape(blocks),
                    stream[:rng.randrange(len(stream))], "incomplete")
    if what in DIFFERENCES:
        return Made(name, what, shape(blocks), stream, "difference",
                    data=bytes(out), difference=what)
    after = bytes(rng.randrange(256) for _ in range(rng.choice([0, 2, 6])))
    if what in MESSAGES:
        return Made(name, what, shape(blocks), stream + after, "invalid",
                    message=MESSAGES[what])
    return Made(name, what, shape(blocks), stream + after, "no-stream")


def generated():
    return [make(index) for index in range(ROUNDS * len(SCHEDULE))]


def corners(made):
    """How many of the valid streams come to each corner."""
    count = {}
    for m in made:
        if m.what == "valid":
            for note in m.notes:
                count[note] = count.get(note, 0) + 1
    return dict(sorted(count.items()))


if __name__ == "__main__":
    made = generated()
    for m in made:
        print(f"{m.name}: {m.shape}; {len(m.input)} bytes of input"
              + (f", {len(m.data)} of data" if m.data is not None else ""))
    print(f"of the {sum(m.what == 'valid' for m in made)} valid streams:")
    for note, count in corners(made).items():
        print(f"  {count:3} have {note}")
