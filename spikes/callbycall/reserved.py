#!/usr/bin/env python3
"""Obligation 27, tried on pristine zlib and on the function: a first
block of the reserved type is refused at once.

The rule.  At the start of a raw stream, or after the two bytes of a
zlib header that zlib takes and that asks for no dictionary: when the
first byte of the Deflate data is in hand and its block type is the
reserved one (bits 1 and 2 both set), the call uses up to that byte and
no more, writes nothing, asks for no memory, and returns Z_DATA_ERROR.
For every flush value, any room, and whatever the allocator would
answer.  The header may have been used by earlier calls, or be given
with the byte.

Tried at every window the cases of the set use: a raw stream at 8 to
15; a zlib stream at 0 and at 8 to 15, with a header that names each
window no larger than the one asked for.  (A header that names a larger
window is refused at the header, by another rule.)  Every first byte
with the reserved type, 64 of them; the header and the byte cut every
way; room 0, 1 and 64; the three flush values; the allocator granting
and refusing.  A call after the refusal is added, which has to answer
Z_DATA_ERROR and do nothing.

With --wrong-rule the rule is made wrong, and with --wrong-answer
zlib's answers are: the check has to break each time.

Usage: reserved.py --zlib PROGRAM --zlib-plain PROGRAM --model PROGRAM
                   [--wrong-rule NAME | --wrong-answer NAME]
"""
import argparse
import itertools
import subprocess
import sys

WRONG_RULES = ["the-byte-after-is-used", "refused-with-z-buf-error",
               "any-block-type-is-refused"]
WRONG_ANSWERS = ["a-byte-written", "the-byte-not-used", "memory-asked-for",
                 "goes-on", "a-byte-more-used"]


def header(named, level):
    cmf = ((named - 8) << 4) | 8
    flg = level << 6
    flg += (31 - (cmf * 256 + flg) % 31) % 31
    return f"{cmf:02x}{flg:02x}"


def cuts(n):
    """The ways to cut n header bytes and the byte after them into
    calls: the sizes of the calls before the one that has the byte in
    hand, which is then offered with what follows."""
    if n == 0:
        return [[]]
    return [[], [1], [2], [1, 1], [0, 2], [1, 0, 1]]


def cases():
    out = []
    firsts = [b for b in range(256) if (b >> 1) & 3 == 3]
    configs = [("raw", w, "") for w in range(8, 16)]
    for asked in [0] + list(range(8, 16)):
        for named in range(8, 16):
            if asked and named > asked:
                continue
            for level in ((0, 2) if named in (8, 15) else (named % 4,)):
                configs.append(("zlib", asked, header(named, level)))
    for kind, bits, head in configs:
        n = len(head) // 2
        for b, before, room, flush, grant in itertools.product(
                firsts, cuts(n), (0, 1, 64), "nsf", "gr"):
            # not every first byte at every cut: the byte's low bits
            # choose which cuts it is tried with, so that each cut has
            # every flush, room and answer, and each byte some cut
            if n and (b + len(before) + sum(before)) % 3:
                continue
            calls = [f"{k}:{room}:{flush}:{grant}" for k in before]
            calls.append(f"{n + 6}:{room}:{flush}:{grant}")
            calls.append("5:64:n:g")
            out.append((f"r{len(out)} {kind} {bits} {head}{b:02x}0102030405 "
                        + ",".join(calls), n, len(before)))
    return out


def run(program, text):
    done = subprocess.run([program], input=text, capture_output=True, text=True)
    if done.returncode != 0:
        sys.exit(f"reserved: ERROR {program} stopped: {done.stderr[-300:]}")
    return done.stdout.splitlines()


def check(case, n, at, row, wrong_rule):
    """None if the row keeps the rule; or what is wrong."""
    words = row.split()
    if words[0] != case.split()[0] or words[-2:] != ["-", "S"]:
        return "the row is not the case's, or data was written or a window made"
    events = [tuple(int(x) for x in w.split(":")[:4]) for w in words[1:-2]]
    if len(events) != at + 2:
        return "not an answer for each call"
    for i, e in enumerate(events[:at]):
        if e[0] not in (0, -5) or e[2:] != (0, 0):
            return f"call {i + 1}, before the byte is in hand, answers {e}"
    want_used = n + 1 + (1 if wrong_rule == "the-byte-after-is-used" else 0)
    want_ret = -5 if wrong_rule == "refused-with-z-buf-error" else -3
    e = events[at]
    if e[0] != want_ret or e[2:] != (0, 0):
        return f"the call with the byte in hand answers {e}"
    if sum(x[1] for x in events[:at + 1]) != want_used:
        return f"{sum(x[1] for x in events[:at + 1])} bytes used, not {want_used}"
    if events[at + 1] != (-3, 0, 0, 0):
        return f"the call after the refusal answers {events[at + 1]}"
    return None


def spoil(row, at, how):
    words = row.split()
    f = words[1 + at].split(":")
    if how == "a-byte-written":
        f[2] = "1"
    elif how == "the-byte-not-used":
        f[1] = str(int(f[1]) - 1)
    elif how == "memory-asked-for":
        f[3] = "32768"
    elif how == "goes-on":
        f[0] = "0"
    elif how == "a-byte-more-used":
        f[1] = str(int(f[1]) + 1)
    words[1 + at] = ":".join(f)
    return " ".join(words)


def main():
    p = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    p.add_argument("--zlib", required=True)
    p.add_argument("--zlib-plain", required=True)
    p.add_argument("--model", required=True)
    p.add_argument("--wrong-rule", choices=WRONG_RULES)
    p.add_argument("--wrong-answer", choices=WRONG_ANSWERS)
    args = p.parse_args()
    made = cases()
    if args.wrong_rule == "any-block-type-is-refused":
        # the same cases with a first byte of a stored block
        made = [(c.replace(c.split()[3], c.split()[3][:2 * n] + "00"
                           + c.split()[3][2 * n + 2:], 1), n, at)
                for c, n, at in made]
    text = "".join(c + "\n" for c, _, _ in made)
    rows = run(args.zlib, text)
    if len(rows) != len(made):
        sys.exit(f"reserved: ERROR {len(rows)} rows for {len(made)} cases")
    broken = 0
    first = None
    for (c, n, at), row in zip(made, rows):
        if args.wrong_answer:
            row = spoil(row, at, args.wrong_answer)
        problem = check(c, n, at, row, args.wrong_rule)
        if problem:
            broken += 1
            first = first or f"{c.split()[0]} {' '.join(c.split()[1:3])}: {problem}"
    wrong = args.wrong_rule or args.wrong_answer
    if wrong:
        what = "rule" if args.wrong_rule else "answer"
        if broken:
            print(f"reserved: with the wrong {what} {wrong} the check "
                  f"breaks, as it should: {broken} times")
            return 0
        print(f"reserved: ERROR with the wrong {what} {wrong} the rule held")
        return 1
    if broken:
        print(f"reserved: ERROR the rule is broken {broken} times: {first}")
        return 1
    plain, ours = run(args.zlib_plain, text), run(args.model, text)
    if plain != rows:
        print("reserved: ERROR the two builds of zlib differ")
        return 1
    if ours != rows:
        n = sum(1 for a, b in zip(rows, ours) if a != b) + abs(len(rows) - len(ours))
        print(f"reserved: ERROR the function differs from zlib in {n} rows")
        return 1
    kinds = {}
    for c, _, _ in made:
        k = " ".join(c.split()[1:3])
        kinds[k] = kinds.get(k, 0) + 1
    print(f"reserved: {len(made)} schedules, at {len(kinds)} settings of kind "
          f"and window: a first block of the reserved type is refused by "
          f"the call that has its first byte in hand, which uses up to that "
          f"byte, writes nothing and asks for no memory; in both builds of "
          f"zlib, and the function answers the same")
    return 0


if __name__ == "__main__":
    sys.exit(main())
