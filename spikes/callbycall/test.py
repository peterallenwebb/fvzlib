#!/usr/bin/env python3
"""The test of step 5, call by call: the whole call with any window
against pristine zlib, on a fixed and numbered set of cases.

A case is an input, the kind of stream, the window asked for, and the
calls: what each is offered, its room, its flush value, what the
allocator answers during it, and for some a byte that the caller changes
before it.  The same cases are given to two builds of pristine zlib
(`calls`) and to the function written out from Rocq (`model`).

Compared between zlib and the function, field by field: for each call
the return value, the bytes used, the bytes written, the bytes asked of
the allocator, total_in, total_out and adler; and for each case the data
and what inflateEnd gives back, in order.

Compared between the two builds of zlib, and not said by the function:
data_type and the text of msg, after each call.

THE SET.  The cases are made here, the same every time, from:
  given     the differential test's raw Deflate inputs and zlib streams
            of at most 3,000 bytes
  crafted   ../windows/craft.py's streams, one copy each at a distance a
            byte under a window's size, the size, and a byte over; raw,
            and as zlib streams whose headers name that window
  made      streams of zlib's own deflate with copies from about a
            chosen distance back; as zlib streams their headers name
            windows from 512 bytes to 32K
  by hand   the inputs of HAND below
at the windows WINDOWS_FOR gives each, cut in the ways of `ways`, with
flush values and allocator's answers drawn by a fixed seed.  SET.json
holds the set's number and the SHA-256 of its inputs and of its cases,
the fields compared, and the differences planted.  The test fails if
what it makes is not the set of that number.  A change to any of them
is a new number: `--new-set`.

REFUSED AGAIN.  With --refused-again what is run is not the set but
each case of it whose answers were drawn as granted or as a mix, again
with every request for memory refused, and the kept runs.  So the first
request each such case comes to is refused, wherever it is.  (A mix
can come out with every answer a refusal; such a case is run again as
it is.)  The set
and its number are as they are.  The wrong versions that must then
differ from zlib are those of TOLD_REFUSED.  The timing is not done.

The test also fails:
  - if a kept run of zlib (KEPT) does not come out as written here;
  - if the cases never show a thing listed in NEED;
  - unless each difference planted in the function's answers is
    reported, and nothing else is;
  - unless each wrong version of the function differs from zlib;
  - if the function, given each given input whole with room for all its
    data, takes a minute or more for all of them;
  - if, in a case with every request refused, zlib makes a second
    request, or a call after the refusal does anything but return
    Z_MEM_ERROR;
  - if, in a row of zlib or of the function, a request is not for the
    window's size as the case gives it, a second window is made, or
    what is given back is not a window exactly when one was granted
    (own_window: it reads nothing the function's driver makes).

Usage: test.py --zlib PROGRAM --zlib-plain PROGRAM --model PROGRAM
               --out DIRECTORY --raw FILE --wrapped FILE --crafted FILE
               --made-raw FILE --made-zlib FILE --set SET.json
               [--share N] [--new-set] [--refused-again]
               [--wrong NAME=PROGRAM ...]
               [--wrong-cases N]
"""
import argparse
import collections
import concurrent.futures
import hashlib
import json
import os
import pathlib
import random
import re
import subprocess
import sys
import time
import zlib as pyzlib

LONGEST = 3000        # bytes: a longer given input is cut in no ways
LIMIT = 60            # seconds: the design's limit for the given inputs whole
FIELDS = ["ret", "used", "written", "asked", "total_in", "total_out", "adler"]
CASE_FIELDS = ["data", "given_back"]
RECORDED = ["data_type", "msg"]
CRAFTED = re.compile(r"^w(\d+)-d(\d+)-b(\d+)-l(\d+)-n(\d+)$")
MADE = re.compile(r"^(raw|zlib)-L(\d+)-v(\d+)-b(\d+)$")

# Inputs written by hand: every run has them, at every window.
HAND = [
    ("raw", "hand_far_copy", "000300fcff616263039200"),
    ("raw", "hand_copy", "73c40600"),
    ("raw", "hand_stored_open", "000300fcff616263"),
    ("zlib", "hand_dictionary", "78bb0102030400"),
    ("zlib", "hand_aa", "789c4b4c0400012500c3"),
    ("zlib", "hand_aa_wrong_check", "789c4b4c0400012500c4"),
    ("zlib", "hand_aa_window_256", "08d74b4c0400012500c3"),
    ("zlib", "hand_stored", "789c010300fcff616263024d0127"),
    ("zlib", "hand_stored_no_data", "789c010400fbff"),
    ("zlib", "hand_no_header", "00004b"),
]

# Runs of zlib that the design or a review names.  Each is a case of its
# own, and zlib's answers to it are kept here: RET:USED:WROTE:ASKED for
# each call, and what inflateEnd gives back.  The test fails if zlib
# gives others.  The names of the two given inputs are the differential
# test's.
KEPT = [
    # The pending copy: data that waits for room is written by a call
    # that is given nothing.
    ("kept/pending_copy", "raw", 15, "hand_copy", "4:1:n:g,0:63:n:g",
     ["0:4:1:32768", "1:0:20:0"], "WS"),
    # A distance too far back, with exact room: the call that reads it
    # has no room and reports nothing; the next refuses.
    ("kept/far_copy_exact_room", "raw", 15, "hand_far_copy",
     "11:3:n:g,11:303:n:g", ["0:10:3:32768", "-3:0:0:0"], "WS"),
    ("kept/far_copy_exact_room_finish", "raw", 15, "hand_far_copy",
     "11:3:f:g,11:303:f:g", ["-5:10:3:32768", "-3:0:0:0"], "WS"),
    # What is asked of the allocator depends on how the calls are cut:
    # the table of the design's fifth trial.
    ("kept/aa_all_ten", "zlib", 15, "hand_aa", "10:2:n:r",
     ["1:10:2:0"], "S"),
    ("kept/aa_nine_refused", "zlib", 15, "hand_aa", "9:2:n:r,10:2:n:g",
     ["-4:9:2:32768", "-4:0:0:0"], "S"),
    ("kept/aa_nine_finish", "zlib", 15, "hand_aa", "9:2:f:r,10:2:n:g",
     ["-5:9:2:0", "1:1:0:0"], "S"),
    ("kept/raw_end_asks", "raw", 15, "hand_copy", "4:21:n:g",
     ["1:4:21:32768"], "WS"),
    ("kept/raw_end_finish", "raw", 15, "hand_copy", "4:21:f:g",
     ["1:4:21:0"], "S"),
    # The read-ahead that the review of 2026-12-27 asked step 5 to keep:
    # with no room zlib takes the header and two bytes more, not all of
    # the body it was offered.
    ("kept/no_read_ahead", "zlib", 15, "hand_aa", "6:0:n:g,0:0:n:g",
     ["0:4:0:0", "-5:0:0:0"], "S"),
    # A header that names a larger window than was asked for is refused
    # at the header.  Asked for nought, the header's own is taken, and
    # is what the allocator is asked for.
    ("kept/header_larger", "zlib", 8, "hand_aa", "10:2:n:g,10:2:n:g",
     ["-3:2:0:0", "-3:0:0:0"], "S"),
    ("kept/header_own", "zlib", 0, "hand_aa_window_256", "9:2:n:g,10:2:n:g",
     ["0:9:2:256", "1:1:0:0"], "WS"),
    # A caller that changes a byte no call has used.
    ("kept/changed_unused", "raw", 15, "hand_stored_open",
     "8:1:n:g,8:9:n:g:0.7a", ["0:6:1:32768", "0:2:2:0"], "WS"),
    # The two streams of finding F1, whose distance is greater than the
    # window their header names, paused a byte either side of where
    # zlib's answer changes.
    ("kept/f1_beyond_256", "zlib", 0, "distance_beyond_the_header_window",
     "315:256:n:g,315:1000:n:g", ["0:263:256:256", "1:52:47:0"], "WS"),
    ("kept/f1_beyond_257", "zlib", 0, "distance_beyond_the_header_window",
     "315:257:n:g,315:1000:n:g", ["0:264:257:256", "-3:46:43:0"], "WS"),
    ("kept/f1_review_256", "zlib", 0, "review_window_256_distance_257",
     "14:256:n:g,14:1000:n:g", ["0:7:256:256", "1:7:4:0"], "WS"),
    ("kept/f1_review_257", "zlib", 0, "review_window_256_distance_257",
     "14:257:n:g,14:1000:n:g", ["0:9:257:256", "-3:0:0:0"], "WS"),
]

# What the cases have to show, by the counts made below.
# The wrong versions that the cases refused again must tell from zlib:
# those that are wrong about a refusal, or about what is asked for.
TOLD_REFUSED = ["refusal-forgotten", "refused-counts", "asks-for-32k",
                "asked-for-ignored"]

NEED = ["ret 0", "ret 1", "ret 2", "ret -3", "ret -4", "ret -5",
        "asked, flush n", "asked, flush s", "asked, flush f",
        "refused the window", "a call after the window was refused",
        "asked by the call that ended the stream",
        "Z_BUF_ERROR with something done",
        "a call with no room", "a call after the end",
        "a call after a refusal of the stream",
        "a call after a dictionary was asked for",
        "a byte changed that no call had used",
        "a header refused for its window",
        "an input at a window that zlib ends in one way and refuses in another"]
NEED += [f"asked for {1 << b} bytes" for b in range(8, 16)]
NEED += [f"cases {kind} {b}" for kind in ("raw", "zlib") for b in range(8, 16)]
NEED += ["cases zlib 0", "given back S", "given back WS"]
# The window at the edge: a request at each window of each kind, with a
# header's window below the window asked for and the same as it, and a
# header refused for a window one bit above.
NEED += [f"asked, raw at {b}" for b in range(8, 16)]
NEED += [f"asked, zlib at {b}" for b in [0] + list(range(8, 16))]
NEED += ["asked, the header's window below the window asked for",
         "asked, the header's window the same as the window asked for",
         "a header refused for a window one bit above the window asked for"]


def header_window(digits):
    """The bits of the window that a zlib stream's header names; 15 if
    the header is not one zlib takes."""
    if len(digits) >= 4:
        cmf, flg = int(digits[0:2], 16), int(digits[2:4], 16)
        if cmf & 15 == 8 and cmf >> 4 <= 7 and (cmf * 256 + flg) % 31 == 0:
            return 8 + (cmf >> 4)
    return 15


def as_zlib(raw, named):
    """A zlib stream around raw Deflate, whose header names 2^named."""
    cmf = ((named - 8) << 4) | 8
    flg = (31 - (cmf * 256) % 31) % 31
    try:
        check = pyzlib.adler32(pyzlib.decompressobj(-15).decompress(raw))
    except pyzlib.error:
        check = 1
    return bytes([cmf, flg]) + raw + check.to_bytes(4, "big")


def read(path, longest=None, empty=False):
    """The inputs of a file, by name.  An input of no bytes is written
    `-` and is left out unless `empty` is set: the cases of the set are
    made without it, and the limit of a minute is timed with it."""
    out = []
    for line in pathlib.Path(path).read_text().splitlines():
        words = line.split()
        if len(words) == 2 and (empty or words[1] != "-") and (
                longest is None or len(words[1]) <= 2 * longest):
            out.append((words[0], words[1]))
    return out


def windows_for(source, kind, name, rng):
    """The windows asked for, for an input."""
    if source == "hand":
        asked = list(range(8, 16))
    elif source == "given":
        asked = [15, rng.randint(8, 14)]
    else:
        m = CRAFTED.match(name.split("@")[0])
        if m:
            w = int(m.group(1))
            asked = sorted({w, min(w + 1, 15), max(w - 1, 8)})
        else:
            m = MADE.match(name)
            w = 8
            while m and w < 15 and (1 << w) < int(m.group(2)):
                w += 1
            asked = sorted({8, max(w - 1, 8), w, min(w + 1, 15), 15})
    if kind == "zlib":
        asked = [0] + asked
    return asked


def ways(name, n, length, W, rng):
    """Lists of calls for an input of `n` bytes that gives `length`
    bytes of data when it is given whole at this window, whose size is
    `W`.  A call is (offered, room) or (offered, room, change)."""
    big = length + 300
    out = [[(n, big)],
           [(n, length)],
           [(n, max(0, length - 1)), (n, 1)],
           [(n, 0), (n, length), (n, 0)],
           [(n, length // 2), (n, big)],
           [(n, W), (n, W), (n, big)],
           [(n, rng.randint(1, max(2, 2 * W))), (n, big)]]
    k = rng.randint(1, 9)
    if k <= n:
        out.append([(n - k, big), (n, big)])
        out.append([(n - k, length), (n, 0)])
    calls = []
    for _ in range(rng.randint(2, 10)):
        offered = rng.choice([0, 1, 2, 3, rng.randint(0, n), rng.randint(0, n), n])
        room = rng.choice([0, 1, 2, rng.randint(0, length + 2),
                           rng.randint(0, length + 2), length, W, big])
        calls.append((offered, room))
    out.append(calls)
    out.append([(1, 1)] * min(n + length + 2, 40))
    out.append([(rng.randint(1, 4), rng.randint(0, 3))
                for _ in range(min(n + length + 2, 40))])
    # the caller changes a byte that the first call did not use
    change = f"{rng.randint(0, 5)}.{rng.randint(0, 255):02x}"
    out.append([(n, rng.randint(0, max(0, length - 1))), (n, big, change)])
    out.append([(max(0, n - rng.randint(1, 6)), rng.randint(0, length)),
                (n, big, change)])
    m = CRAFTED.match(name.split("@")[0])
    if m:
        p = int(m.group(3)) + int(m.group(4))      # data before the copy
        for rooms in ([p, big], [p + 1, big], [p, 0, big], [p + 1, 0, 7, big],
                      [max(1, p - 1), 1, big], [max(1, p - W), W, big],
                      [max(1, p - W + 1), W, big]):
            out.append([(n, r) for r in rooms])
    return out, big


def cases_for(source, kind, name, bits, digits, length, again=False):
    """The cases of one input at one window.  With `again`, not those
    cases but each of them whose answers were drawn as granted or as a
    mix, with every request for memory refused: so the first request that its
    calls come to is refused, wherever it is.  Nothing is drawn for
    that, so the cases of the set are the same either way."""
    n = len(digits) // 2
    W = 1 << (bits if bits else header_window(digits))
    rng = random.Random(f"{kind}/{name}/{bits}")
    made, big = ways(name, n, length, W, rng)
    out = []
    for w, calls in enumerate(made):
        tail = calls + [(n, big), (n, big)]
        # two cases of each way; one, drawn, for a long input
        versions = (0, 1) if n <= LONGEST else (rng.randint(0, 1),)
        for v in versions:
            policy = rng.choice(["n", "s", "f", "mixed"])
            answers = "g" if v == 0 else rng.choice(["r", "mixed"])
            words = []
            for call in tail:
                f = rng.choice("nsf") if policy == "mixed" else policy
                g = rng.choice("gr") if answers == "mixed" else answers
                word = f"{call[0]}:{call[1]}:{f}:{g}"
                if len(call) == 3:
                    word += ":" + call[2]
                words.append(word)
            if not again:
                out.append(f"{kind}/{name}@{bits}/{w}{policy[0]}{answers[0]} "
                           f"{kind} {bits} {digits} {','.join(words)}")
            elif answers != "r":
                refused = []
                for word in words:
                    parts = word.split(":")
                    parts[3] = "r"
                    refused.append(":".join(parts))
                out.append(f"{kind}/{name}@{bits}/{w}{policy[0]}{answers[0]}r "
                           f"{kind} {bits} {digits} {','.join(refused)}")
    return out


def run(program, text, extra=()):
    done = subprocess.run([str(pathlib.Path(program).resolve()), *extra],
                          input=text, capture_output=True, text=True)
    if done.returncode != 0:
        sys.exit(f"test: ERROR {program} stopped: {done.stderr[-400:]}")
    return done.stdout.splitlines()


def in_parts(program, lines, parts, side=None):
    """The program's rows for the lines, run in parts side by side.
    With `side`, a directory, also the rows of the files it writes."""
    size = max(1, (len(lines) + parts - 1) // parts)
    chunks = ["\n".join(lines[i:i + size]) + "\n"
              for i in range(0, len(lines), size)]

    def one(numbered):
        i, text = numbered
        if side is None:
            return run(program, text), []
        where = side / f"side-{i}.txt"
        rows = run(program, text, (str(where),))
        return rows, where.read_text().splitlines()

    out, beside = [], []
    with concurrent.futures.ThreadPoolExecutor(max_workers=parts) as pool:
        for rows, more in pool.map(one, enumerate(chunks)):
            out += rows
            beside += more
    return out, beside


def rows_wrong(lines, rows, who):
    """None if the program gave one row to each case, in the cases'
    order and with their names; or what is wrong."""
    if len(rows) != len(lines):
        return f"{who} gave {len(rows)} rows for {len(lines)} cases"
    for line, row in zip(lines, rows):
        name = line.split()[0]
        if not row.split() or row.split()[0] != name:
            return f"{who} gave the row {row[:60]!r} for the case {name}"
    return None


def rows_whole(cases, rows, beside, who):
    """None if each row is whole: an answer of every field for each
    call the case asks, as many in the row beside it, the data as long
    as the calls say they wrote, and no more used than the input has;
    or what is wrong.  The counts below read the rows side by side, and
    a short row would be read as far as it goes."""
    for case, row, rec in zip(cases, rows, beside):
        words, r = case.split(), row.split()
        calls, answers = words[4].split(","), r[1:-2]
        if len(answers) != len(calls):
            return (f"{who} gave {len(answers)} answers for the "
                    f"{len(calls)} calls of {words[0]}")
        if len(rec.split()) - 1 != len(calls):
            return (f"{who} gave {len(rec.split()) - 1} notes beside the "
                    f"{len(calls)} calls of {words[0]}")
        fields = [a.split(":") for a in answers]
        if any(len(f) != len(FIELDS) for f in fields):
            return f"{who} gave an answer without every field in {words[0]}"
        wrote = sum(int(f[2]) for f in fields)
        if wrote != (0 if r[-2] == "-" else len(r[-2]) // 2):
            return (f"{who} gave data that is not as long as the calls of "
                    f"{words[0]} say they wrote")
        if sum(int(f[1]) for f in fields) > (
                0 if words[3] == "-" else len(words[3]) // 2):
            return f"{who} used more than the input of {words[0]} has"
    return None


def refused_once(cases, rows):
    """Of the cases in which every request for memory is refused, and
    zlib's rows for them: (None, with a request, with none) if no case
    makes more than one request, the call that makes it returns
    Z_MEM_ERROR, and each call after it returns Z_MEM_ERROR having
    used, written and asked nothing; or (what is wrong, 0, 0)."""
    asked_once = asked_never = 0
    for case, row in zip(cases, rows):
        words = case.split()
        if any(c.split(":")[3] != "r" for c in words[4].split(",")):
            continue
        refused = False
        for answer in row.split()[1:-2]:
            ret, used, wrote, asked = answer.split(":")[:4]
            if refused and (ret, used, wrote, asked) != ("-4", "0", "0", "0"):
                return (f"after its request was refused, a call of "
                        f"{words[0]} answered {ret}:{used}:{wrote}:{asked}",
                        0, 0)
            if asked != "0":
                if ret != "-4":
                    return (f"a call of {words[0]} was refused {asked} "
                            f"bytes and returned {ret}", 0, 0)
                refused = True
        asked_once += refused
        asked_never += not refused
    return None, asked_once, asked_never


def refused_once_checks():
    """The check of refused_once, on rows made right and made wrong."""
    case = "c raw 15 00 1:1:n:r,1:1:n:r,1:1:n:r"
    tail = ":0:0:1 - S"
    right = [f"c 0:1:0:0{tail[:6]} -4:1:0:32768{tail[:6]} -4:0:0:0{tail}",
             f"c 0:1:0:0{tail[:6]} 0:1:0:0{tail[:6]} -5:0:0:0{tail}"]
    wrong = [f"c 0:1:0:0{tail[:6]} 0:1:0:32768{tail[:6]} -4:0:0:0{tail}",
             f"c -4:1:0:32768{tail[:6]} -4:0:0:32768{tail[:6]} -4:0:0:0{tail}",
             f"c -4:1:0:32768{tail[:6]} -4:1:0:0{tail[:6]} -4:0:0:0{tail}",
             f"c -4:1:0:32768{tail[:6]} -4:0:0:0{tail[:6]} 0:0:0:0{tail}"]
    for row in right:
        if refused_once([case], [row])[0] is not None:
            sys.exit(f"test: ERROR refused_once refuses a right row: {row}")
    for row in wrong:
        if refused_once([case], [row])[0] is None:
            sys.exit(f"test: ERROR refused_once lets a wrong row by: {row}")
    granted = "c raw 15 00 1:1:n:g,1:1:n:r,1:1:n:r"
    if refused_once([granted], [wrong[0]]) != (None, 0, 0):
        sys.exit("test: ERROR refused_once reads a case that grants")


def own_window(case, row):
    """Of a case and a row of answers for it, from the case alone: None
    if every request the row shows is for the window's size, which is 2
    to the bits asked for, or for a zlib stream at 0, 2 to the bits its
    header names; if no second window is made; and if what is given
    back is WS exactly when a request was granted, and S otherwise.  Or
    what is wrong.  It reads nothing the function's driver makes."""
    name, kind, bits, digits, calls = case.split()
    bits = int(bits)
    size = 1 << (bits if bits else header_window(digits))
    words = row.split()
    made = False
    for call, answer in zip(calls.split(","), words[1:-2]):
        asked = int(answer.split(":")[3])
        if asked:
            if asked != size:
                return (f"a call of {name} asked for {asked} bytes, and "
                        f"the window is {size}")
            if call.split(":")[3] == "g":
                if made:
                    return f"{name} was granted a second window"
                made = True
    if words[-1] != ("WS" if made else "S"):
        return (f"{name} gives back {words[-1]}, and a window was "
                f"{'made' if made else 'not made'}")
    return None


def own_window_checks():
    """The check of own_window, on rows made right and made wrong."""
    tail = ":0:0:1 - "
    raw = "c raw 9 00 1:1:n:g,1:1:n:g"
    refused = "c raw 9 00 1:1:n:r,1:1:n:g"
    named = "c zlib 0 2853 1:1:n:g,1:1:n:g"      # the header names 1K
    under = "c zlib 12 2853 1:1:n:g,1:1:n:g"     # 1K named, 4K asked for
    right = [(raw, f"c 0:1:0:512{tail[:6]} 0:1:0:0{tail}WS"),
             (raw, f"c 0:1:0:0{tail[:6]} 0:1:0:0{tail}S"),
             (refused, f"c -4:1:0:512{tail[:6]} -4:0:0:0{tail}S"),
             (named, f"c 0:1:0:1024{tail[:6]} 0:1:0:0{tail}WS"),
             (under, f"c 0:1:0:4096{tail[:6]} 0:1:0:0{tail}WS")]
    wrong = [(raw, f"c 0:1:0:1024{tail[:6]} 0:1:0:0{tail}WS"),
             (raw, f"c 0:1:0:512{tail[:6]} 0:1:0:0{tail}S"),
             (raw, f"c 0:1:0:0{tail[:6]} 0:1:0:0{tail}WS"),
             (raw, f"c 0:1:0:512{tail[:6]} 0:1:0:512{tail}WS"),
             (refused, f"c -4:1:0:512{tail[:6]} -4:0:0:0{tail}WS"),
             (named, f"c 0:1:0:32768{tail[:6]} 0:1:0:0{tail}WS"),
             (under, f"c 0:1:0:1024{tail[:6]} 0:1:0:0{tail}WS")]
    for case, row in right:
        if own_window(case, row) is not None:
            sys.exit(f"test: ERROR own_window refuses a right row: {row}")
    for case, row in wrong:
        if own_window(case, row) is None:
            sys.exit(f"test: ERROR own_window lets a wrong row by: {row}")


def differences(theirs, ours):
    """Where two lists of rows differ, field by field: (case, call,
    field).  The call is counted from 1, and is 0 for a field of the
    case.  Rows that cannot be read field by field differ in `row`."""
    out = []
    for a, b in zip(theirs, ours):
        if a == b:
            continue
        wa, wb = a.split(), b.split()
        name = wa[0] if wa else "?"
        if len(wa) != len(wb) or len(wa) < 3:
            out.append((name, 0, "row"))
            continue
        found = False
        for i, (x, y) in enumerate(zip(wa[1:-2], wb[1:-2]), 1):
            fx, fy = x.split(":"), y.split(":")
            if len(fx) != len(FIELDS) or len(fy) != len(FIELDS):
                out.append((name, i, "row"))
                found = True
                continue
            for field, p, q in zip(FIELDS, fx, fy):
                if p != q:
                    out.append((name, i, field))
                    found = True
        for field, p, q in zip(CASE_FIELDS, wa[-2:], wb[-2:]):
            if p != q:
                out.append((name, 0, field))
                found = True
        if not found:
            out.append((name, 0, "row"))
    return out


def plant(rows, where):
    """The rows with one field changed at each of `where`: (index of the
    row, call, field)."""
    rows = list(rows)
    for at, call, field in where:
        words = rows[at].split()
        if call == 0:
            i = len(words) - 2 + CASE_FIELDS.index(field)
            words[i] = ("00" + words[i]) if field == "data" else (
                "S" if words[i] != "S" else "WS")
        else:
            parts = words[call].split(":")
            j = FIELDS.index(field)
            parts[j] = ("ffffffff" if parts[j] != "ffffffff" else "00000000") \
                if field == "adler" else str(int(parts[j]) + 1)
            words[call] = ":".join(parts)
        rows[at] = " ".join(words)
    return rows


def draw_planted(cases, names, seed):
    """A difference to plant for each field compared: the case and the
    call, drawn by a seed."""
    rng = random.Random(seed)
    planted = []
    for field in FIELDS + CASE_FIELDS:
        at = rng.randrange(len(cases))
        count = cases[at].rsplit(" ", 1)[1].count(",") + 1
        call = 0 if field in CASE_FIELDS else rng.randint(1, count)
        planted.append({"case": names[at], "call": call, "field": field})
    return planted


def main():
    parser = argparse.ArgumentParser()
    for name in ("zlib", "zlib_plain", "model", "out", "raw", "wrapped",
                 "crafted", "made_raw", "made_zlib", "set"):
        parser.add_argument("--" + name.replace("_", "-"), required=True,
                            type=pathlib.Path)
    parser.add_argument("--share", type=int, default=1)
    parser.add_argument("--new-set", action="store_true")
    parser.add_argument("--refused-again", action="store_true")
    parser.add_argument("--wrong", action="append", default=[])
    parser.add_argument("--wrong-cases", type=int, default=6000)
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    parts = os.cpu_count() or 4

    # ---- the inputs
    inputs = []            # (source, kind, name, digits)
    inputs += [("given", "raw", n, d) for n, d in read(args.raw, LONGEST)]
    inputs += [("given", "zlib", n, d) for n, d in read(args.wrapped, LONGEST)]
    crafted = read(args.crafted)
    inputs += [("crafted", "raw", n, d) for n, d in crafted]
    for name, digits in crafted:
        m = CRAFTED.match(name)
        named = int(m.group(1)) if m else 15
        inputs.append(("crafted", "zlib", f"{name}@h{named}",
                       as_zlib(bytes.fromhex(digits), named).hex()))
    inputs += [("made", "raw", n, d) for n, d in read(args.made_raw)]
    inputs += [("made", "zlib", n, d) for n, d in read(args.made_zlib)]
    inputs += [("hand", kind, n, d) for kind, n, d in HAND]
    # an input that is given twice, name and bytes, is taken once
    by_name, once = {}, []
    for source, kind, name, digits in inputs:
        if (kind, name) in by_name:
            if by_name[(kind, name)] != digits:
                sys.exit(f"test: ERROR two inputs are named {kind} {name}")
            continue
        by_name[(kind, name)] = digits
        once.append((source, kind, name, digits))
    inputs = once
    inputs_hash = hashlib.sha256("".join(
        f"{s} {k} {n} {d}\n" for s, k, n, d in inputs).encode()).hexdigest()

    # ---- each input at each of its windows; how much data it gives
    # whole there is asked of zlib
    items = []
    for source, kind, name, digits in inputs:
        rng = random.Random(f"windows/{kind}/{name}")
        for bits in windows_for(source, kind, name, rng):
            items.append((source, kind, name, bits, digits))
    first = [f"{kind}/{name}@{bits} {kind} {bits} {digits} "
             f"{len(digits) // 2}:4000000:n:g"
             for _, kind, name, bits, digits in items]
    rows, _ = in_parts(args.zlib, first, parts)
    problem = rows_wrong(first, rows, "zlib")
    if problem:
        sys.exit(f"test: ERROR {problem}")
    cases = []
    again = []
    for (source, kind, name, bits, digits), row in zip(items, rows):
        data = row.split()[-2]
        length = 0 if data == "-" else len(data) // 2
        cases += cases_for(source, kind, name, bits, digits, length)
        if args.refused_again:
            again += cases_for(source, kind, name, bits, digits, length,
                               again=True)
    for name, kind, bits, of, calls, _, _ in KEPT:
        if (kind, of) not in by_name:
            sys.exit(f"test: ERROR the kept run {name} is of an input, "
                     f"{of}, that is not among the inputs")
        cases.append(f"{name} {kind} {bits} {by_name[(kind, of)]} {calls}")
    names = [c.split(" ", 1)[0] for c in cases]
    if len(set(names)) != len(names):
        sys.exit("test: ERROR two cases have one name")
    # The cases are about 1.3 GB of text: written and hashed a line at a
    # time, so that no second copy of them is held.
    hashed = hashlib.sha256()
    with open(args.out / "cases.txt", "w") as f:
        for c in cases:
            f.write(c + "\n")
            hashed.update(c.encode() + b"\n")
    calls_in_all = sum(c.rsplit(" ", 1)[1].count(",") + 1 for c in cases)

    # ---- the differences planted in the function's answers: one for
    # each field, at cases and calls drawn by a seed fixed here
    planted = draw_planted(cases, names, "planted")

    wrong = [w.split("=", 1) for w in args.wrong]
    made = {
        "inputs": {"count": len(inputs), "sha256": inputs_hash},
        "cases": {"count": len(cases), "calls": calls_in_all,
                  "sha256": hashed.hexdigest()},
        "compared": {"each call": FIELDS, "each case": CASE_FIELDS},
        "recorded": RECORDED,
        "windows": {"raw": list(range(8, 16)), "zlib": [0] + list(range(8, 16))},
        "flush": ["Z_NO_FLUSH", "Z_SYNC_FLUSH", "Z_FINISH"],
        "allocator": ["grants", "refuses"],
        "kept": [k[0] for k in KEPT],
        "planted": planted,
        "wrong versions": sorted(n for n, _ in wrong),
    }
    if args.new_set:
        old = json.loads(args.set.read_text())["number"] if args.set.exists() else 0
        args.set.write_text(json.dumps({"number": old + 1, **made}, indent=1) + "\n")
        print(f"test: set {old + 1} written to {args.set}: "
              f"{len(inputs)} inputs, {len(cases)} cases, {calls_in_all} calls")
        return 0
    kept_set = json.loads(args.set.read_text())
    number = kept_set.pop("number")
    if kept_set != made:
        differ = sorted(k for k in set(kept_set) | set(made)
                        if kept_set.get(k) != made.get(k))
        sys.exit(f"test: ERROR what was made is not set {number}: these "
                 f"differ: {', '.join(differ)}.  A changed set is a new "
                 "number: see the README")
    print(f"test: set {number}: {len(inputs)} inputs, {len(cases)} cases, "
          f"{calls_in_all} calls")
    sources = collections.Counter(f"{s} {k}" for s, k, _, _ in inputs)
    print("test: the inputs: " + ", ".join(
        f"{v} {k}" for k, v in sorted(sources.items())))
    at_windows = collections.Counter(f"{k} {b}" for _, k, _, b, _ in items)
    print(f"test: {len(items)} inputs each at a window: " + ", ".join(
        f"{v} {k}" for k, v in sorted(
            at_windows.items(), key=lambda kv: (kv[0].split()[0],
                                                int(kv[0].split()[1])))))

    # ---- the cases refused again: what is run is then not the set but
    # each case of it whose answers were drawn as granted or as a mix,
    # with every request for memory refused; and the kept runs
    if args.refused_again:
        cases = again + cases[len(cases) - len(KEPT):]
        names = [c.split(" ", 1)[0] for c in cases]
        if len(set(names)) != len(names):
            sys.exit("test: ERROR two cases have one name")
        planted = draw_planted(cases, names, "planted again")
        print(f"test: refused again: {len(again)} cases of set {number}, "
              f"each with every request for memory refused, "
              f"{sum(c.rsplit(' ', 1)[1].count(',') + 1 for c in again)} "
              f"calls; and the {len(KEPT)} kept runs as they are")

    # ---- the cases run: all, or one in `share` by a seed, and always
    # the kept runs and the cases with a planted difference
    if args.share > 1:
        must = {k[0] for k in KEPT} | {p["case"] for p in planted}
        rng = random.Random(f"share/{number}")
        pick = [i for i, name in enumerate(names)
                if name in must or rng.randrange(args.share) == 0]
    else:
        pick = list(range(len(cases)))
    some = [cases[i] for i in pick]
    index = {names[i]: j for j, i in enumerate(pick)}
    print(f"test: {len(some)} cases are run: one in {args.share}, and the "
          "kept runs")

    side = args.out / "side"
    side.mkdir(exist_ok=True)
    theirs, beside = in_parts(args.zlib, some, parts, side)
    plain, beside_plain = in_parts(args.zlib_plain, some, parts, side)
    began = time.monotonic()
    ours, _ = in_parts(args.model, some, parts)
    took = time.monotonic() - began
    (args.out / "zlib.txt").write_text("\n".join(theirs) + "\n")
    (args.out / "zlib-recorded.txt").write_text("\n".join(beside) + "\n")
    (args.out / "model.txt").write_text("\n".join(ours) + "\n")
    for rows, who in ((theirs, "zlib"), (plain, "the second build of zlib"),
                      (ours, "the function"), (beside, "zlib's second file"),
                      (beside_plain, "the second build's second file")):
        problem = rows_wrong(some, rows, who)
        if problem:
            sys.exit(f"test: ERROR {problem}")
    failed = False

    # ---- the two builds of zlib
    if theirs != plain:
        d = differences(theirs, plain)
        print(f"test: ERROR the two builds of zlib differ: {d[:5]}")
        failed = True
    if beside != beside_plain:
        n = sum(1 for a, b in zip(beside, beside_plain) if a != b)
        print(f"test: ERROR the two builds of zlib differ in data_type or "
              f"msg in {n} cases")
        failed = True

    # ---- the kept runs
    for name, _, _, _, _, want, back in KEPT:
        words = theirs[index[name]].split()
        got = [":".join(a.split(":")[:4]) for a in words[1:-2]]
        if got != want or words[-1] != back:
            print(f"test: ERROR the kept run {name}: zlib answers "
                  f"{' '.join(got)} {words[-1]}, not {' '.join(want)} {back}")
            failed = True

    # ---- zlib and the function
    differ = differences(theirs, ours)
    for name, call, field in differ[:8]:
        j = index[name]
        print(f"test: DIFFERENT {name}, call {call}, {field}\n"
              f"  case:     {' '.join(some[j].split()[1:3])} "
              f"{some[j].split()[3][:40]} {some[j].split()[4][:200]}\n"
              f"  zlib:     {' '.join(theirs[j].split()[1:-2])[:300]} "
              f"{theirs[j].split()[-1]}\n"
              f"  function: {' '.join(ours[j].split()[1:-2])[:300]} "
              f"{ours[j].split()[-1]}")
    if differ:
        cases_differ = len({d[0] for d in differ})
        print(f"test: ERROR the function and zlib differ in {cases_differ} "
              f"cases, {len(differ)} fields")
        failed = True

    # ---- what the cases show
    problem = rows_whole(some, theirs, beside, "zlib")
    if problem:
        sys.exit(f"test: ERROR {problem}")
    refused_once_checks()
    problem, asked_once, asked_never = refused_once(some, theirs)
    if problem:
        sys.exit(f"test: ERROR {problem}")
    print(f"test: of the cases with every request refused, {asked_once} "
          f"come to a request and {asked_never} to none; none comes to "
          f"two, and each call after the refusal returns Z_MEM_ERROR "
          f"having used, written and asked nothing")
    own_window_checks()
    for who, rows in (("zlib", theirs), ("the function", ours)):
        for case, row in zip(some, rows):
            problem = own_window(case, row)
            if problem:
                sys.exit(f"test: ERROR in the rows of {who}, {problem}")
    print(f"test: in zlib's rows and in the function's, by the case alone: "
          f"each request is for the window's size, no second window is "
          f"made, and a window is given back exactly when one was granted")
    count = collections.Counter()
    endings = collections.defaultdict(set)
    messages = collections.Counter()
    data_types = collections.Counter()
    for case, row, rec in zip(some, theirs, beside):
        words = case.split()
        kind, bits, digits = words[1], words[2], words[3]
        n = len(digits) // 2
        count[f"cases {kind} {bits}"] += 1
        answers = row.split()[1:-2]
        count[f"given back {row.split()[-1]}"] += 1
        pos, state = 0, "going"
        refused_window = False
        for call, answer, r in zip(words[4].split(","), answers,
                                   rec.split()[1:]):
            c = call.split(":")
            ret, used, wrote, asked = answer.split(":")[:4]
            dt, msg = r.split(":", 1)
            count["calls"] += 1
            count[f"ret {ret}"] += 1
            messages[msg] += 1
            data_types[dt] += 1
            if c[1] == "0":
                count["a call with no room"] += 1
            if state == "ended":
                count["a call after the end"] += 1
            if state == "refused":
                count["a call after a refusal of the stream"] += 1
            if state == "dictionary":
                count["a call after a dictionary was asked for"] += 1
            if refused_window:
                count["a call after the window was refused"] += 1
            if len(c) == 5 and int(c[4].split(".")[0]) < n - pos:
                count["a byte changed that no call had used"] += 1
            if asked != "0":
                count[f"asked, flush {c[2]}"] += 1
                count[f"asked for {asked} bytes"] += 1
                count[f"asked, {kind} at {bits}"] += 1
                if kind == "zlib" and bits != "0":
                    count["asked, the header's window "
                          + ("below" if header_window(digits) < int(bits)
                             else "the same as")
                          + " the window asked for"] += 1
                if ret == "-4":
                    count["refused the window"] += 1
                    refused_window = True
                if ret == "1":
                    count["asked by the call that ended the stream"] += 1
            if ret == "-5" and (used != "0" or wrote != "0"):
                count["Z_BUF_ERROR with something done"] += 1
            if ret == "-3" and msg == "invalid_window_size":
                count["a header refused for its window"] += 1
                if header_window(digits) == int(bits) + 1:
                    count["a header refused for a window one bit above "
                          "the window asked for"] += 1
            if ret == "1":
                state = "ended"
            elif ret == "-3":
                state = "refused"
            elif ret == "2":
                state = "dictionary"
            pos += int(used)
        if not refused_window and state in ("ended", "refused"):
            endings[words[0].rsplit("/", 1)[0]].add(state)
    count["an input at a window that zlib ends in one way and refuses in "
          "another"] = sum(1 for e in endings.values() if len(e) == 2)
    print(f"test: {len(some)} cases, {count['calls']} calls of zlib, "
          f"{len({d[0] for d in differ})} cases different; the function "
          f"took {took:.0f} seconds")
    for key in sorted(count):
        if key != "calls":
            print(f"test:   {key}: {count[key]}")
    print("test: recorded, and the same in both builds of zlib: data_type "
          + ", ".join(f"{k} in {v}" for k, v in sorted(
              data_types.items(), key=lambda kv: int(kv[0])))
          + " calls; msg "
          + ", ".join(f"{k.replace('_', ' ') if k != '-' else 'none'} in {v}"
                      for k, v in sorted(messages.items())))
    if args.share == 1 and not args.refused_again:
        missing = [k for k in NEED if count[k] == 0]
        if missing:
            print(f"test: ERROR the cases never show: {', '.join(missing)}")
            failed = True

    # ---- the differences planted in the function's answers: each must
    # be reported, and nothing else
    if not differ:
        where = [(index[p["case"]], p["call"], p["field"]) for p in planted]
        got = differences(theirs, plant(ours, where))
        want = sorted((p["case"], p["call"], p["field"]) for p in planted)
        if sorted(got) != want:
            print(f"test: ERROR {len(planted)} differences were planted and "
                  f"the report is not of them alone: {sorted(got)[:12]}")
            failed = True
        else:
            print(f"test: {len(planted)} differences planted in the "
                  "function's answers, one in each field compared: each is "
                  "reported, and nothing else")
        # and a row lost, and a row under another name
        lost = rows_wrong(some, ours[:-1], "the function")
        other = list(ours)
        other[0] = "x" + other[0]
        if not lost or not rows_wrong(some, other, "the function"):
            print("test: ERROR a lost row or a row under another name is "
                  "not reported")
            failed = True

    # ---- the wrong versions of the function, on a sample by a seed
    rng = random.Random(f"wrong/{number}")
    few_at = sorted(rng.sample(range(len(some)),
                               min(len(some), args.wrong_cases)))
    few = [some[i] for i in few_at]
    few_zlib = [theirs[i] for i in few_at]
    for name, program in wrong:
        got, _ = in_parts(program, few, parts)
        problem = rows_wrong(few, got, f"the wrong version {name}")
        if problem:
            sys.exit(f"test: ERROR {problem}")
        d = differences(few_zlib, got)
        fields = collections.Counter(f for _, _, f in d)
        print(f"test: wrong version {name}: differs from zlib in "
              f"{len({x[0] for x in d})} of {len(few)} cases: "
              + ", ".join(f"{k} {v}" for k, v in sorted(fields.items())))
        if not d and args.refused_again and name not in TOLD_REFUSED:
            # with every request refused no window is ever held, so a
            # wrong version that differs only with a window is the same
            print(f"test:   {name} is not told from zlib by these cases, "
                  f"and is not asked to be")
        elif not d:
            print(f"test: ERROR the wrong version {name} is not told from zlib")
            failed = True

    if args.refused_again:
        print("test: FAILED" if failed else "test: passed")
        return 1 if failed else 0

    # ---- the limit of a minute: the function given each given input
    # whole, in one call with room for all its data
    # zlib is asked first how much data each gives, since the function's
    # room is a number counted out one by one
    # every given input, the two of no bytes among them, and the five
    # that are too long to be cut into cases
    whole = [(kind, name, digits)
             for path, kind in ((args.raw, "raw"), (args.wrapped, "zlib"))
             for name, digits in read(path, empty=True)]
    ask = [f"{kind}/{name} {kind} 15 {digits} {len(digits) // 2}:4000000:n:g"
           for kind, name, digits in whole]
    rows = run(args.zlib, "\n".join(ask) + "\n")
    if rows_wrong(ask, rows, "zlib"):
        sys.exit("test: ERROR zlib did not answer every given input whole")
    whole = [f"{kind}/{name} {kind} 15 {digits} {len(digits) // 2}:"
             f"{(0 if row.split()[-2] == '-' else len(row.split()[-2]) // 2) + 300}:n:g"
             for (kind, name, digits), row in zip(whole, rows)]
    wtext = "\n".join(whole) + "\n"
    theirs_whole = run(args.zlib, wtext)
    began = time.monotonic()
    ours_whole = run(args.model, wtext)
    took_whole = time.monotonic() - began
    if rows_wrong(whole, theirs_whole, "zlib") or theirs_whole != ours_whole:
        print("test: ERROR the function and zlib differ on a given input whole")
        failed = True
    none = sum(1 for line in whole if line.split()[3] == "-")
    long = sum(1 for line in whole
               if line.split()[3] != "-" and len(line.split()[3]) > 2 * LONGEST)
    print(f"test: every given input whole, {len(whole)} of them, in one call "
          f"with room for all its data: the same as zlib, and the function "
          f"takes {took_whole:.1f} seconds for all of them, timed once")
    print(f"test: those {len(whole)} are the fixed inputs of the differential "
          f"test, each at 32K with every request granted: {none} of no bytes "
          f"and {long} of more than {LONGEST} bytes among them, which are "
          f"not among the set's given inputs.  The inputs made for this "
          f"set are not timed")
    if took_whole >= LIMIT:
        print(f"test: ERROR that is not less than {LIMIT} seconds")
        failed = True

    print("test: FAILED" if failed else "test: passed")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
