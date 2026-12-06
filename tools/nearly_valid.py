#!/usr/bin/env python3
"""Nearly valid inputs: streams with small changes made to them.

An input is a seed with one, two or three changes, each one of

    flip    one bit changed
    flip2   two bits changed
    set     one byte given another value
    drop    one byte taken out
    add     one byte put in
    cut     one bit changed, and the end cut off
    join    the beginning of the input and the end of another seed

A seed is (name, bytes).  It is drawn with a weight that is the square
root of its length.  Everything is drawn from a generator the caller
gives, so the same generator gives the same inputs.

tools/campaign.py makes its inputs this way, by the million.  The
differential test of the build makes a few hundred, always the same, for
its fixed set: tools/deflate_differential.py and
tools/zlib_differential.py.
"""
import math
import random

CHANGES = ("flip", "flip2", "set", "drop", "add", "cut", "join")
HOW_MANY = (1, 1, 1, 2, 2, 3)   # changes in an input, drawn from these


def flipped(data, bit):
    out = bytearray(data)
    out[bit // 8] ^= 1 << (bit % 8)
    return bytes(out)


def changed(rng, data, seeds):
    """One change to `data`, which is not empty: its name, and the bytes."""
    how = rng.choice(CHANGES)
    bits = 8 * len(data)
    if how == "flip":
        return how, flipped(data, rng.randrange(bits))
    if how == "flip2":
        return how, flipped(flipped(data, rng.randrange(bits)),
                            rng.randrange(bits))
    if how == "set":
        at = rng.randrange(len(data))
        return how, data[:at] + bytes([rng.randrange(256)]) + data[at + 1:]
    if how == "drop":
        at = rng.randrange(len(data))
        return how, data[:at] + data[at + 1:]
    if how == "add":
        at = rng.randrange(len(data) + 1)
        return how, data[:at] + bytes([rng.randrange(256)]) + data[at:]
    if how == "cut":
        return how, flipped(data, rng.randrange(bits))[
            :rng.randrange(1, len(data) + 1)]
    other = rng.choice(seeds)[1]
    return how, (data[:rng.randrange(1, len(data) + 1)]
                 + other[rng.randrange(len(other)):])


def draw(rng, count, seeds):
    """Up to `count` inputs: (how it was made, bytes) for each.  No two
    have the same bytes, and none is a seed."""
    weights = [math.sqrt(len(data)) for _, data in seeds]
    seen = {data for _, data in seeds}
    made = []
    for _ in range(20 * count):
        if len(made) == count:
            break
        name, data = rng.choices(seeds, weights)[0]
        made_by = [name]
        for _ in range(rng.choice(HOW_MANY)):
            if not data:
                break
            how, data = changed(rng, data, seeds)
            made_by.append(how)
        if data not in seen:
            seen.add(data)
            made.append(("~".join(made_by), data))
    return made


def fixed(label, count, seeds):
    """The inputs for a fixed set: always the same for the same label,
    count and seeds."""
    made = draw(random.Random(f"fvzlib nearly valid {label}"), count, seeds)
    if len(made) != count:
        raise ValueError(f"only {len(made)} inputs of {count} for {label}")
    return made
