#!/usr/bin/env python3
"""A first block of the reserved type after a dictionary, tried against
pristine zlib.

Obligation 27 of spikes/streamobligations is of a stream with no
dictionary.  The drafts DObligations.v and DRawObligations.v say it
again after a dictionary: `drefuses` and `rrefuses`.  Of a stream that
has taken its dictionary and has used none of the Deflate data, the
call that is given the first byte of the data, where that byte begins a
block of the reserved type, returns Z_DATA_ERROR, uses that byte and no
more, writes nothing, and asks for no memory.  And nothing was written
since the dictionary.  This tries the rule against zlib.

A zlib stream: a header that names a dictionary, its identifier, then
the data; the dictionary is given at the request.  A raw stream: one
dictionary given before the first call of inflate.  Every window from 8
to 15 bits, four dictionaries from 1 byte to 40,000, six reserved bytes
each, with 0, 1 or 5 bytes after; the stream given whole, a byte at a
time, and cut in two at every place; three flush values; room 0, 1 and
64.

After the dictionary is taken the data is given as the cut says, and
each script is run a second time with two calls that give no input
between the dictionary and the data: the collaborator's review of
2026-12-30 found that the first scripts had no such call, and gave a
zlib stream whole after its dictionary whatever the cut.

Every row is first checked to be the trial's: one answer to each call,
the data as long as the calls say they wrote, one dictionary and it
taken, a zlib stream asking for it at its sixth byte, and the rule
speaking exactly once.  A row that is not is reported as such and
stops the run, apart from a rule that fails.  `--spoiled` spoils every
row in one way, and each has to be reported.

A wrong rule has to be broken, and so has an answer of zlib's made
wrong: `--wrong-rule` and `--wrong-answer`.  A wrong answer has to be
refused in every script.  The rule made wrong about memory expects one
request where the rule expects none; the answer made wrong about memory
makes one, and has to be refused by the rule and taken by that wrong
rule.

With `--model` the function written out from Rocq is run on the
scripts with a window of 15 bits, the one window it has with a
dictionary, and each of its rows has to be zlib's.

The programs are dictcalls and dmodel.  It uses the scripts' form of
rules.py and the comparison of dtrial.py."""
import argparse
import itertools
import random
import sys
import zlib

import dtrial
import rules as R

WRONG_RULES = ("before-the-dictionary", "one-byte-more", "asks-for-memory")
WRONG_ANSWERS = ("returns-ok", "uses-one-more", "writes-a-byte", "asks-for-memory")
SPOILED = ("a-call-dropped", "a-stray-byte", "the-dictionary-refused",
           "an-answer-twice")

# two calls that give no input, between the dictionary and the data
IDLE = (("i", 0, 0, "f"), ("i", 0, 64, "s"))


def header(bits):
    """The two bytes of a header that names a dictionary."""
    cmf = ((bits - 8) << 4) | 8
    flg = 0x20 | (2 << 6)
    flg += 31 - ((cmf << 8) | flg) % 31
    return bytes([cmf, flg])


def cuts(total):
    """Ways of giving the stream: whole, a byte at a time, and cut in
    two at each place."""
    out = [[total], [1] * total]
    for at in range(1, total):
        out.append([at, total - at])
    return out


def calls(kind, d, total, first, cut, room, flush, idle):
    """The calls of one script.  The stream is given up to each place of
    the cut in turn.  A zlib stream asks for its dictionary at the call
    that uses its sixth byte, and uses no more in that call; the
    dictionary is given then, and the rest up to the same place of the
    cut is given after.  A raw stream has its dictionary first."""
    ops = []

    def dictionary():
        ops.append(("d", d))
        if idle:
            ops.extend(IDLE)
    if kind == "raw":
        dictionary()
    pos = 0
    for bound in itertools.accumulate(cut):
        ops.append(("i", bound - pos, room, flush))
        if kind == "zlib" and pos < first <= bound:
            dictionary()
            if bound > first:
                ops.append(("i", bound - first, room, flush))
        pos = bound
    ops.append(("i", total, room, flush))
    return ops


def scripts():
    r = random.Random("reserved-after-a-dictionary")
    dicts = [b"a", b"hello hello", bytes(range(256)) * 3, r.randbytes(40000)]
    reserved = [b for b in range(256) if b & 6 == 6]
    out = []
    for kind in ("zlib", "raw"):
        for bits in range(8, 16):
            for d in dicts:
                for b in r.sample(reserved, 6):
                    more = r.randbytes(r.choice([0, 1, 5]))
                    if kind == "zlib":
                        stream = (header(bits) + zlib.adler32(d).to_bytes(4, "big")
                                  + bytes([b]) + more)
                        first = 6
                    else:
                        stream = bytes([b]) + more
                        first = 0
                    for cut in cuts(len(stream)):
                        for flush in "nsf":
                            for room in (0, 1, 64):
                                for idle in (False, True):
                                    ops = calls(kind, d, len(stream), first, cut,
                                                room, flush, idle)
                                    s = R.Script(f"r{len(out)}", kind, stream, ops, bits=bits)
                                    s.first = first
                                    s.idle = idle
                                    out.append(s)
    return out


def shape(s, row):
    """None if the row is the trial's, or what is wrong with it.  This
    is not the rule: a row that fails here is no evidence about it."""
    if not dtrial.well_formed(s.line(), row):
        return "not one answer to each call, under the script's name"
    answers, data = R.parse(row)
    if len(answers) != len(s.ops) or any(a[0] != op[0] for a, op in zip(answers, s.ops)):
        return "the answers are not the calls'"
    wrote = sum(a[3] for a in answers if a[0] == "i")
    if len(data) != wrote:
        return f"{len(data)} bytes of data where the calls wrote {wrote}"
    if any(min(a[2:7]) < 0 for a in answers if a[0] == "i"):
        return "a count below nought"
    at = [i for i, a in enumerate(answers) if a[0] == "d"]
    if len(at) != 1:
        return "not one dictionary"
    k = at[0]
    if answers[k][1] != 0:
        return "the dictionary was not taken"
    used = sum(a[2] for a in answers[:k])
    if s.kind == "zlib":
        if k == 0 or answers[k - 1][1] != 2 or used != s.first:
            return "the dictionary was not asked for at the sixth byte"
    elif k != 0:
        return "a raw stream's dictionary is not first"
    return None


def check(s, row, wrong_rule, wrong_answer):
    """(times the rule spoke, what broke) for one script's row."""
    answers, data = R.parse(row)
    assert len(answers) == len(s.ops), "check is for rows that have the trial's shape"
    pos = 0
    taken = final = hit = False
    said = 0
    broke = []
    wrote_all = 0
    for op, ans in zip(s.ops, answers):
        if op[0] == "d":
            taken = taken or ans[1] == 0
            continue
        _, ret, used, wrote, req, _tin, _tout, _ad = ans
        offered = min(op[1], len(s.stream) - pos)
        before = pos
        speaks = (taken and not final and not hit and before == s.first
                  and offered > 0)
        if wrong_rule == "before-the-dictionary":
            speaks = not final and not hit and before + offered > s.first
        if speaks:
            if wrong_answer == "returns-ok":
                ret = 0
            if wrong_answer == "uses-one-more":
                used += 1
            if wrong_answer == "writes-a-byte":
                wrote += 1
            if wrong_answer == "asks-for-memory":
                req += 1
        pos += used
        wrote_all += wrote
        if speaks:
            hit = True
            said += 1
            want = 2 if wrong_rule == "one-byte-more" else 1
            want_req = 1 if wrong_rule == "asks-for-memory" else 0
            ok = (ret == -3 and used == want and pos == s.first + want
                  and wrote_all == 0 and req == want_req)
            if not ok:
                broke.append(f"{s.name} {s.kind} bits {s.bits}: ret {ret}, used {used}, "
                             f"written {wrote_all}, asked {req}")
        if ret in (1, -3, -4, -2):
            final = True
    return said, broke


def spoil(name, row):
    """A row that is not the trial's, made from one that is."""
    words = row.split()
    if name == "a-call-dropped":
        return " ".join(words[:-2] + words[-1:])
    if name == "a-stray-byte":
        return " ".join(words[:-1] + ["61" if words[-1] == "-" else words[-1] + "61"])
    if name == "an-answer-twice":
        return " ".join(words[:-1] + words[-2:])
    assert name == "the-dictionary-refused"
    k = next(i for i, w in enumerate(words) if w.startswith("d:"))
    f = words[k].split(":")
    f[1] = "-3"
    return " ".join(words[:k] + [":".join(f)] + words[k + 1:])


def tally(ss, rows, wrong_rule, wrong_answer):
    """(scripts where the rule did not speak exactly once, scripts where
    it broke, examples)."""
    not_once = scripts_broken = 0
    examples = []
    for s, row in zip(ss, rows):
        n, b = check(s, row, wrong_rule, wrong_answer)
        not_once += n != 1
        scripts_broken += bool(b)
        examples += b[:1]
    return not_once, scripts_broken, examples


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--zlib", required=True, help="dictcalls, built over pristine zlib")
    parser.add_argument("--model", help="dmodel, the function written out from Rocq")
    parser.add_argument("--wrong-rule", choices=WRONG_RULES,
                        help="check a rule made wrong; it has to break")
    parser.add_argument("--wrong-answer", choices=WRONG_ANSWERS,
                        help="make zlib's answer wrong; the rule has to refuse it")
    parser.add_argument("--spoiled", choices=SPOILED,
                        help="spoil every row; each has to be reported as not the trial's")
    args = parser.parse_args()
    ss = scripts()
    lines = [s.line() for s in ss]
    rows = R.run_all(args.zlib, lines)
    if len(rows) != len(ss):
        print(f"reserved: ERROR {len(ss)} scripts and {len(rows)} rows")
        return 1

    if args.spoiled:
        missed = [s.name for s, row in zip(ss, rows)
                  if shape(s, spoil(args.spoiled, row)) is None]
        if missed:
            print(f"reserved: ERROR with every row spoiled by {args.spoiled}, "
                  f"{len(missed)} were taken as the trial's, the first {missed[0]}")
            return 1
        print(f"reserved: with every row spoiled by {args.spoiled}, all {len(ss)} "
              f"are reported as not the trial's, as they should be")
        return 0

    bad = [(s.name, why) for s, row in zip(ss, rows)
           for why in [shape(s, row)] if why]
    if bad:
        print(f"reserved: ERROR {len(bad)} rows are not the trial's; nothing is "
              f"said of the rule.  The first: {bad[0][0]}: {bad[0][1]}")
        return 1

    not_once, broken, examples = tally(ss, rows, args.wrong_rule or "",
                                       args.wrong_answer or "")
    if not_once:
        print(f"reserved: ERROR the rule did not speak exactly once in {not_once} "
              f"scripts; nothing is said of the rule")
        return 1

    if args.wrong_rule:
        if not broken:
            print(f"reserved: ERROR with the wrong rule {args.wrong_rule} the rule held")
            return 1
        print(f"reserved: with the wrong rule {args.wrong_rule} the check breaks, "
              f"in {broken} of {len(ss)} scripts, as it should")
        return 0
    if args.wrong_answer:
        if broken != len(ss):
            print(f"reserved: ERROR the wrong answer {args.wrong_answer} is refused in "
                  f"{broken} of {len(ss)} scripts, not in all")
            return 1
        said = f"reserved: the wrong answer {args.wrong_answer} is refused in all {len(ss)} scripts"
        if args.wrong_answer == "asks-for-memory":
            # the rule made wrong about memory has to take this answer:
            # a wrong rule that nothing could meet shows nothing
            n2, b2, _ = tally(ss, rows, "asks-for-memory", "asks-for-memory")
            if n2 or b2:
                print(f"reserved: ERROR the rule made wrong about memory does not take "
                      f"the answer made wrong about memory, in {b2} scripts")
                return 1
            said += ", and taken by the rule made wrong about memory in all"
        print(said + ", as it should be")
        return 0

    for b in examples[:5]:
        print("reserved: ERROR broken:", b[:400])
    if broken:
        return 1
    idle = sum(s.idle for s in ss)
    print(f"reserved: passed: the rule spoke once in each of {len(ss)} scripts "
          f"and held in each; {idle} of them have two calls with no input "
          f"between the dictionary and the data")
    if args.model:
        # the function with a dictionary has the window of 15 bits only
        full = [(s, row) for s, row in zip(ss, rows) if s.bits == 15]
        mrows = R.run_all(args.model, [s.line() for s, _ in full])
        differ = [(s.name, why or "the function answers nothing")
                  for (s, z), m in zip(full, mrows)
                  for why, stopped in [dtrial.same(s.line(), z, m)] if why or stopped]
        if differ or not full:
            print(f"reserved: ERROR the function differs from zlib in {len(differ)} "
                  f"of {len(full)} scripts.  The first: {differ[:1]}")
            return 1
        print(f"reserved: passed: the function answers each of the {len(full)} scripts "
              f"with a window of 15 bits as zlib does")
    return 0


if __name__ == "__main__":
    sys.exit(main())
