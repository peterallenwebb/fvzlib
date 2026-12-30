#!/usr/bin/env python3
"""A caller's loop with a dictionary, tried against pristine zlib.

DLoop.v proves from the drafts, and DCaller.v of the function, what the
loop of a caller with a dictionary comes to on a stream.  This runs
that loop on pristine zlib, and on the function written out from Rocq,
and checks on each what the theorems say.

The caller.  For a zlib stream it calls inflate until a call returns
other than Z_OK; gives the dictionary; and calls inflate until a call
returns other than Z_OK.  For a raw stream it gives the dictionary
before the first call.  Every call is offered some input while any is
left, from where the calls before left off, and room for a byte at
least, with Z_NO_FLUSH or Z_SYNC_FLUSH.  How much is offered and how
much room is the way of cutting: all at once, a byte at a time, room
for one byte, a byte and room for one, and pieces at random.  A byte
at a time is left out where the stream is over 3,000 bytes, room for
one byte where the data is, and a byte and room for one where the two
together are over 4,000.

What is checked, where the stream is N bytes and stands for M bytes of
data, and other bytes may follow it:

- the request.  The first loop of a zlib stream stops at a call that
  returns Z_NEED_DICT with the dictionary's Adler-32 in adler, the six
  bytes of the header used, and nothing written, within six calls.
- the dictionary is taken.  inflateSetDictionary returns Z_OK and asks
  for the window.
- work.  A call that returns Z_OK used a byte or wrote one.
- the end.  The loop stops with Z_STREAM_END.
- the data.  What was written is the data.
- the stream.  The bytes used are the stream's, and none after it.
- the bound.  No more than N + M + 1 calls of inflate were made.
- the function.  The function written out from Rocq answers every call
  as zlib does.

The scripts are static: a script lists its calls before zlib is run.
So a zlib stream is run twice, once to find the call that asks, and
once with the dictionary given after that call.  A script has more
calls than its way of cutting can need, and where a byte is offered
with room for one it has one call more than the bound allows.  A loop
that runs out of calls breaks the rule for the end.

It uses the scripts' form and the program of rules.py."""
import argparse
import collections
import random
import sys
import zlib

import rules as R
import dtrial as T

WRONG_RULES = ("ok-uses-a-byte", "ok-writes-a-byte", "the-request-after-the-header",
               "calls-within-the-bytes", "the-dictionary-is-used")
WRONG_ANSWERS = ("an-idle-call", "stops-short", "a-byte-of-data", "a-byte-further",
                 "the-request-late", "the-dictionary-refused", "one-call-too-many")
WRONG = ""
count = collections.Counter()
broken = []
Z_OK, Z_STREAM_END, Z_NEED_DICT = 0, 1, 2


def law(name, holds, where, why=""):
    count[name] += 1
    if not holds:
        count[name + " BROKEN"] += 1
        if len(broken) < 6:
            broken.append(f"{name}: {where}: {why}")


def cuts(way, n_left, m, r):
    """How much each call is offered, its room and its flush value.
    There are more calls than the way of cutting can need, and never
    more than one beyond the bound: a loop that runs out of them breaks
    the rule for the end."""
    most = n_left + m + 2
    if way == "whole":
        return [("i", max(1, n_left), m + 64, "n")] * min(most, 6)
    if way == "bytes":
        return [("i", 1, m + 64, "n")] * min(most, n_left + 6)
    if way == "room1":
        return [("i", max(1, n_left), 1, "n")] * min(most, m + 6)
    if way == "one-one":
        return [("i", 1, 1, "n")] * most
    return [("i", r.randrange(1, 80), r.randrange(1, 90), r.choice("nns"))
            for _ in range(min(most, (n_left + m) // 4 + 60))]


WAYS = ("whole", "bytes", "room1", "one-one", "pieces")


class Case:
    def __init__(self, name, kind, d, data, stream, after):
        self.name, self.kind, self.d, self.data = name, kind, d, data
        self.stream, self.after = stream, after


def make_cases(small):
    cases = []
    sizes = [(1, 0), (1, 1), (5, 40), (30, 300), (300, 300), (300, 2500)]
    if not small:
        sizes += [(5000, 2500), (40000, 6000), (30, 0), (300, 1)]
    for kind in ("zlib", "raw"):
        for ds, n in sizes:
            for level in (0, 1, 9):
                for tail in (0, 3):
                    r = random.Random(f"loop/{kind}/{ds}/{n}/{level}/{tail}")
                    d = R.text(ds, r)
                    data = R.from_dictionary(d, n, r)
                    c = zlib.compressobj(level, zlib.DEFLATED, -15 if kind == "raw" else 15, zdict=d)
                    z = c.compress(data) + c.flush()
                    after = bytes(r.randrange(256) for _ in range(tail))
                    cases.append(Case(f"{kind}-d{ds}-n{n}-l{level}-t{tail}", kind, d, data, z, after))
    return cases


def loop_of(answers):
    """The answers of a loop: up to the first that is not Z_OK."""
    out = []
    for a in answers:
        out.append(a)
        if a[1] != Z_OK:
            return out, True
    return out, False


def first_scripts(cases):
    """For each zlib stream and way, a script that finds the request."""
    out = []
    for c in cases:
        if c.kind != "zlib":
            continue
        for way in WAYS:
            r = random.Random(f"first/{c.name}/{way}")
            ops = cuts(way, len(c.stream) + len(c.after), len(c.data), r)[:7]
            out.append((c, way, R.Script(f"{c.name}-{way}-first", "zlib", c.stream + c.after, ops)))
    return out


def second_scripts(cases, firsts, first_out):
    out = []
    asked_at = {}
    assert len(firsts) == len(first_out)
    for (c, way, s), line in zip(firsts, first_out):
        answers, _ = R.parse(line)
        law("the search for the request: an answer for each call asked",
            len(answers) == len(s.ops), f"{c.name} {way}",
            f"{len(answers)} answers for {len(s.ops)} calls")
        loop, stopped = loop_of(answers)
        asked_at[(c.name, way)] = (s.ops[:len(loop)], stopped)
    for c in cases:
        for way in WAYS:
            n, m = len(c.stream), len(c.data)
            # the longest loops are left out: the function written out
            # from Rocq takes long over thousands of calls
            if way == "one-one" and n + m > 4000:
                continue
            if (way == "bytes" and n > 3000) or (way == "room1" and m > 3000):
                continue
            r = random.Random(f"second/{c.name}/{way}")
            if c.kind == "zlib":
                before, stopped = asked_at[(c.name, way)]
                law("the first loop stops within seven calls", stopped, f"{c.name} {way}")
                if not stopped:
                    continue
                ops = before + [("d", c.d)] + cuts(way, n - 6 + len(c.after), m, r)
            else:
                ops = [("d", c.d)] + cuts(way, n + len(c.after), m, r)
            out.append((c, way, R.Script(f"{c.name}-{way}", c.kind, c.stream + c.after, ops)))
    return out


def change(answers, data, c):
    """zlib's answers with one thing in them made wrong."""
    a = [list(x) for x in answers]
    data = bytearray(data)
    k = next(i for i, x in enumerate(a) if x[0] == "d")
    rest = [i for i in range(k + 1, len(a))]
    last = next((i for i in rest if a[i][1] != Z_OK), None)
    if WRONG == "an-idle-call" and last is not None:
        a.insert(last, ["i", Z_OK, 0, 0, 0, a[last][5], a[last][6], a[last][7]])
    elif WRONG == "stops-short" and last is not None:
        a[last][1] = -5
    elif WRONG == "a-byte-of-data" and data:
        data[len(data) // 2] ^= 1
    elif WRONG == "a-byte-further" and last is not None and c.after:
        a[last][2] += 1
    elif WRONG == "the-request-late" and k > 0:
        a[k - 1][2] += 1
    elif WRONG == "the-dictionary-refused":
        a[k][1] = -4
    elif WRONG == "one-call-too-many" and last is not None:
        # as many idle calls as bring the loop past its bound
        n, m = len(c.stream), len(c.data)
        extra = n + m + 2 - sum(1 for x in a[:last + 1] if x[0] == "i")
        idle = ["i", Z_OK, 1, 0, 0, 0, 0, 0]
        a[last:last] = [list(idle) for _ in range(max(0, extra))]
    return [tuple(x) for x in a], bytes(data)


def check(c, way, s, line):
    answers, data = R.parse(line)
    if WRONG in WRONG_ANSWERS:
        answers, data = change(answers, data, c)
    where = f"{c.name} {way}"
    n, m = len(c.stream), len(c.data)
    k = next(i for i, a in enumerate(answers) if a[0] == "d")
    first, second = answers[:k], answers[k + 1:]
    give = answers[k]
    used1 = sum(a[2] for a in first)
    header = 2 if WRONG == "the-request-after-the-header" else 6
    if c.kind == "zlib":
        ask = first[-1]
        law("the request: Z_NEED_DICT, the dictionary's Adler-32, six bytes used, nothing written, within six calls",
            ask[1] == Z_NEED_DICT and ask[7] == R.adler(c.d) and used1 == header
            and all(a[3] == 0 for a in first) and len(first) <= 6
            and all(a[1] == Z_OK for a in first[:-1]), where, f"{first}")
    law("the dictionary is taken: Z_OK, and the window is asked for",
        give[1] == Z_OK and give[2] == 1, where, f"{give}")
    loop, stopped = loop_of(second)
    for a in first[:-1] + loop[:-1] if stopped else first[:-1] + loop:
        works = a[2] > 0 or a[3] > 0
        if WRONG == "ok-uses-a-byte":
            works = a[2] > 0
        if WRONG == "ok-writes-a-byte":
            works = a[3] > 0
        law("work: a call that returns Z_OK used a byte or wrote one", works, where, f"{a}")
    law("the end: the loop stops with Z_STREAM_END", stopped and loop[-1][1] == Z_STREAM_END,
        where, f"{loop[-1] if loop else None}")
    wrote = sum(a[3] for a in loop)
    law("the data: what was written is the data", data[:wrote] == c.data and wrote == m, where,
        f"{wrote} bytes written of {m}")
    used = used1 + sum(a[2] for a in loop) + (len(c.d) if WRONG == "the-dictionary-is-used" else 0)
    law("the stream: the bytes used are the stream's, and none after it", used == n, where,
        f"{used} used of {n}")
    calls = len(first) + len(loop)
    bound = n if WRONG == "calls-within-the-bytes" else n + m + 1
    law("the bound: no more than N + M + 1 calls of inflate", calls <= bound, where,
        f"{calls} calls, N {n}, M {m}")
    return calls


def main():
    global WRONG
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--zlib", required=True, help="dictcalls, built over pristine zlib")
    parser.add_argument("--model", help="the function written out from Rocq")
    parser.add_argument("--small", action="store_true", help="the smaller streams only")
    parser.add_argument("--wrong-rule", choices=WRONG_RULES,
                        help="check with this rule made wrong: the check has to break")
    parser.add_argument("--wrong-answer", choices=WRONG_ANSWERS,
                        help="check zlib's answers with this made wrong in them: the check has to break")
    parser.add_argument("--spoiled-rows", choices=sorted(R.SPOILED),
                        help="take the function's rows with this done to them: the trial has to stop")
    args = parser.parse_args()
    if args.spoiled_rows and not args.model:
        parser.error("--spoiled-rows is of the function's rows: give --model")
    WRONG = args.wrong_rule or args.wrong_answer or ""
    cases = make_cases(args.small)
    firsts = first_scripts(cases)
    first_out = R.run_all(args.zlib, [s.line() for _, _, s in firsts])
    seconds = second_scripts(cases, firsts, first_out)
    lines = [s.line() for _, _, s in seconds]
    outs = R.run_all(args.zlib, lines)
    if len(outs) != len(seconds):
        print(f"loop: ERROR {len(seconds)} scripts and {len(outs)} lines of answers")
        return 1
    calls = 0
    for (c, way, s), o in zip(seconds, outs):
        calls += check(c, way, s, o)
    if WRONG:
        what = "rule" if args.wrong_rule else "answer"
        if broken:
            print(f"loop: with the wrong {what} {WRONG} the check breaks, as it should: "
                  f"{sum(v for k, v in count.items() if k.endswith(' BROKEN'))} times")
            return 0
        print(f"loop: ERROR with the wrong {what} {WRONG} every rule held")
        return 1
    if args.model:
        try:
            md = R.run_all(args.model, lines,
                           R.SPOILED[args.spoiled_rows] if args.spoiled_rows else None)
        except R.Unpaired as stop:
            if not args.spoiled_rows:
                raise
            print(f"loop: with the function's rows spoiled ({args.spoiled_rows}) "
                  f"the trial stops, as it should: {str(stop)[:110]}")
            return 0
        if args.spoiled_rows:
            print(f"loop: ERROR with the function's rows spoiled "
                  f"({args.spoiled_rows}) the trial went on")
            return 1
        compared = 0
        assert len(lines) == len(outs) == len(md)
        for line, z, m in zip(lines, outs, md):
            wrong, stopped = T.same(line, z, m)
            compared += 1
            law("the function: it answers every call as zlib does", wrong is None and not stopped,
                line.split()[0], wrong or "the function answers nothing")
        if compared != len(seconds):
            print(f"loop: ERROR {compared} of the function's rows were compared, "
                  f"for {len(seconds)} loops")
            return 1
    print(f"loop: {len(seconds)} loops of {len(cases)} streams, {calls} calls of inflate in them")
    for k in sorted(count):
        print(f"loop:   {count[k]:8d}  {k}")
    for b in broken:
        print("loop: ERROR broken:", b[:400])
    if broken:
        return 1
    print(f"loop: passed: every rule held, in {len(seconds)} loops and {calls} calls of zlib")
    return 0


if __name__ == "__main__":
    sys.exit(main())
