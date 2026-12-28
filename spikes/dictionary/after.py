"""Rules for calls of inflate after a dictionary is taken, tried against
pristine zlib.

For step 7 of the design of Milestone 4.  The draft of the obligations
for a dictionary, DObligations.v, says of a call after a dictionary what
the obligations without one say of any call: no byte past the end, the
return value by flush value, the data whatever the check, where a call
stops, a whole stream with other bytes after it, and that what is over
stays over.  This tries each against zlib before it is put to the owner.

The streams are zlib streams with a dictionary from a compressor, at
each window it makes, 512 bytes to 32K.  Each is run as it is, with
other bytes after it, with itself after it, and with a wrong check.
inflateInit2 is given the stream's window, 32K, and 0 for "take the
header's".  A window of 256 bytes is not here: the compressor makes
none.

And the same for a raw stream given one dictionary before the first
call of inflate, which is what DRawObligations.v speaks of: raw streams
from the compressor at the same windows, with a dictionary and with one
of no bytes; as they are, with other bytes after them, with themselves
after them, and cut short by a block of a kind that there is not.  And
with the window refused when the dictionary is given.

And the counters, as DObligations.v and DRawObligations.v have them
since: total_in, total_out and adler at every call, with more scripts
of a zlib stream for them: a call of inflate while the request stands,
the dictionary given twice, and the window refused when the dictionary
is given.

And what is always done, as the two drafts have it since the read of
2026-12-28: output that waits is written when there is room; a wrong
check is refused when it can be; and a check that is cut short is
waited for, with all the data written.  They are obligations 13, 21 and
22 of the text without a dictionary.

And what a call leaves unread, obligation 24 of that text, with zlib
streams of stored blocks added for it, counted apart as "stored:": a call that
returns Z_OK or Z_BUF_ERROR with input unread has read as far as a byte
that it must write.  It is tried by a decoder that is not zlib's C,
Python's, given the dictionary and the bytes used: either it writes a
byte more than zlib has, and the same byte as the data has; or it
writes just what zlib has, and whatever byte is put next it writes that
byte next, which is how the stream stands in a stored block.

It uses the scripts' form and the program of rules.py."""
import argparse
import collections
import random
import sys
import zlib

import rules as R

# A wrong rule to check with, to see that the checks can fail.
WRONG_RULES = ("stops-short", "the-end-takes-what-follows", "a-wrong-check-ends",
               "raw-stops-short", "raw-the-end-takes-what-follows", "raw-no-window-asked",
               "the-header-not-counted", "adler-with-the-dictionary",
               "raw-the-dictionary-counted",
               "a-short-check-is-refused", "a-wrong-check-needs-no-room",
               "writes-with-no-room", "raw-writes-with-no-room",
               "unread-settled-a-byte-earlier", "raw-unread-nothing-waits")
WRONG = ""

count = collections.Counter()
broken = []
# Put before the name of each rule: "stored: " for the streams of stored blocks.
PREFIX = ""


def law(name, holds, script, why=""):
    name = PREFIX + name
    count[name] += 1
    if not holds:
        count[name + " BROKEN"] += 1
        if len(broken) < 30:
            broken.append(f"{name}: {script.name}: {why}")


def ways(left, data_len, r):
    """Ways of calling inflate on the rest of a stream."""
    w = {"whole": [("i", left, data_len + 64, "n")],
         "exact": [("i", left, data_len, "n")],
         "exact-sync": [("i", left, data_len, "s")],
         "finish": [("i", left, data_len + 64, "f")],
         "finish-exact": [("i", left, data_len, "f")],
         "finish-short": [("i", left, max(0, data_len - 1), "f"), ("i", left, 5, "f")]}
    if left <= 400 and data_len <= 3000:
        w["bytes"] = [("i", 1, data_len + 64, "n")] * (left + 2)
        w["bytes-finish"] = [("i", 1, data_len + 64, "f")] * (left + 2)
    if data_len <= 300:
        w["room1"] = [("i", left, 1, "n")] * (data_len + 3)
        w["room0-then"] = [("i", left, 0, "n"), ("i", left, 0, "s"), ("i", left, data_len, "n")]
        # for 13: a byte of room and then none, again and again; and three bytes of room
        w["room1-probe"] = [("i", left, 1, "n"), ("i", left, 0, "s")] * (data_len + 3)
        w["room3"] = [("i", left, 3, "s")] * (data_len // 3 + 3)
    for k in range(3):
        pieces = []
        for _ in range(4 * (left + data_len) // 40 + 12):
            pieces.append(("i", r.randrange(0, 80), r.randrange(0, 90), r.choice("nnsf")))
        pieces += [("i", left, data_len + 64, "n")]
        w[f"pieces{k}"] = pieces
    return w


def make_scripts(level=9):
    """Level 0, stored blocks, is for obligation 24: a call that stops in one."""
    scripts = []
    stored = "" if level else "/stored"
    for cw in range(9, 16):
        size = 1 << cw
        for ds in (3, 300, size + 300):
            for n in (0, 1, 60, 3000):
                if stored and n < 60:
                    continue
                r = random.Random(f"a{cw}/{ds}/{n}{stored}")
                d = R.text(ds, r)
                data = R.from_dictionary(d, n, r)
                c = zlib.compressobj(level, zlib.DEFLATED, cw, zdict=d)
                z = c.compress(data) + c.flush()
                assert z[1] & 0x20
                junk = bytes(r.randrange(256) for _ in range(50))
                variants = {"plain": (z, True), "junk1": (z + b"\x00", True),
                            "junk50": (z + junk, True), "again": (z + z, True),
                            "badcheck-last": (z[:-1] + bytes([z[-1] ^ 1]) + junk[:7], False),
                            "badcheck-first": (z[:-4] + bytes([z[-4] ^ 0x80]) + z[-3:], False)}
                for vname, (stream, right) in variants.items():
                    for bits in sorted({cw, 15, 0}):
                        for way, ops in ways(len(stream) - 6, n, r).items():
                            if bits != 15 and way.startswith(("bytes", "room1", "pieces1", "pieces2")):
                                continue
                            # after the stream is over: inflate, a dictionary, inflate
                            tail = [("i", 10, 10, "n"), ("d", d), ("i", 10, 10, "f"), ("i", 0, 0, "s")]
                            if stored and bits != 15:
                                continue
                            s = R.Script(f"a{cw}/d{ds}/n{n}{stored}/{vname}/b{bits}/{way}", "zlib", stream,
                                         [("i", len(stream), n + 64, "n"), ("d", d)] + ops + tail,
                                         bits=bits)
                            s.expect = dict(data=data, zend=len(z), right=right)
                            scripts.append(s)
    return scripts


def shape(s, answers, got):
    """Of every script, before any rule: one answer of its kind for each
    thing done, and the data written is as long as the calls say.
    Until 2026-12-28 the second was not looked at, and a byte more of
    output passed: the collaborator's review of that day showed it."""
    kinds = [a[0] for a in answers] == [op[0] for op in s.ops]
    law("every thing done has its answer, of its kind", kinds, s)
    total = len(got) == sum(a[3] for a in answers if a[0] == "i")
    law("the data written is as long as the calls say they wrote", total, s)
    return kinds and total


def check(s, answers, got):
    data, zend, right = s.expect["data"], s.expect["zend"], s.expect["right"]
    law("every call has its answer", len(answers) == len(s.ops), s)
    if len(answers) != len(s.ops):
        return
    a0 = answers[0]
    law("the first call asks for the dictionary, with six bytes used",
        a0[1] == 2 and a0[2] == 6 and a0[3] == 0, s, f"{a0}")
    law("the dictionary is taken", answers[1][1] == 0, s, f"{answers[1]}")
    if a0[1] != 2 or answers[1][1] != 0:
        return
    pos, written, over = 6, 0, None
    for op, ans in zip(s.ops[2:], answers[2:]):
        if op[0] == "d":
            _, ret, req, ad = ans
            if over is not None:
                law("over: a dictionary given after the end or a refusal: Z_STREAM_ERROR, no request for memory",
                    ret == -2 and req == 0, s, f"{ans}")
            continue
        _, ret, used, wrote, req, tin, tout, ad = ans
        flush = op[3]
        offered = min(op[1], len(s.stream) - pos)
        room = op[2]
        before_pos, before_written = pos, written
        pos += used
        written += wrote
        why = f"{op} {ans} at {before_pos} of {zend}, {before_written} of {len(data)} written"
        if over is not None:
            law("over: after Z_STREAM_END or Z_DATA_ERROR every call returns the same and does nothing",
                ret == over and used == 0 and wrote == 0 and req == 0, s, why)
            continue
        law("the codes: Z_OK, Z_BUF_ERROR, Z_STREAM_END or Z_DATA_ERROR", ret in (0, -5, 1, -3), s, why)
        law("no memory is asked for", req == 0, s, why)
        law("bounds: no more used than given, no more written than the room",
            used <= offered and wrote <= room, s, why)
        law("15: what is written begins the data, whatever the check",
            got[:written] == data[:written] and written <= len(data), s, why)
        law("4: no byte is used past the end of the stream", pos <= zend, s, why)
        if pos > zend - 4:
            law("15: no byte of the check is used before all the data is written",
                written == len(data), s, why)
        if flush == "f":
            law("9: with Z_FINISH, never Z_OK", ret != 0, s, why)
        else:
            if ret == 0:
                law("9: Z_OK only with something used or written", used > 0 or wrote > 0, s, why)
            if ret == -5:
                law("9: Z_BUF_ERROR, without Z_FINISH, only with nothing used and nothing written",
                    used == 0 and wrote == 0, s, why)
        if ret in (0, -5):
            law("17: Z_OK or Z_BUF_ERROR: all that was given is used, or all the room is filled",
                used == offered or (wrote == room and WRONG != "stops-short"), s, why)
        in_hand = before_pos + offered
        fits = room >= len(data) - before_written
        if zend - 4 <= in_hand < zend and fits:
            codes = (-3,) if WRONG == "a-short-check-is-refused" else (0, -5)
            law("22: the Deflate data in hand with fewer than four bytes after it, and room: "
                "all that was given is used, all the data is written, Z_OK or Z_BUF_ERROR",
                used == offered and written == len(data) and ret in codes, s, why)
        if not right and in_hand >= zend and (fits or WRONG == "a-wrong-check-needs-no-room"):
            law("21: a wrong check in hand, and room for the data: Z_DATA_ERROR, "
                "all the data written, and the four bytes of the check used",
                ret == -3 and written == len(data) and pos == zend, s, why)
        if (before_pos >= zend - 4 and before_written < len(data)
                and (room > 0 or WRONG == "writes-with-no-room")):
            law("13: all the Deflate data used, some of it not written, and room: something is written",
                wrote > 0, s, why)
            if flush == "f":
                count[PREFIX + "   of those, with Z_FINISH"] += 1
        if right and offered >= zend - before_pos and room >= len(data) - before_written:
            end = len(s.stream) if WRONG == "the-end-takes-what-follows" else zend
            law("the rest of the stream given, with room, whatever follows it: Z_STREAM_END, and none of what follows is used",
                ret == 1 and pos == end and written == len(data), s, why)
            if offered > zend - before_pos:
                count[PREFIX + "   of those, with other bytes after the stream in what was given"] += 1
        if ret == 1:
            law("the end: all the stream used and all the data written",
                pos == zend and written == len(data) and right, s, why)
            over = 1
        if ret == -3:
            law("a refusal is of a stream whose check is wrong: all the data written first, and the four bytes of the check used",
                (not right) and written == len(data) and pos == zend, s, why)
            over = -3
    want = 1 if right or WRONG == "a-wrong-check-ends" else -3
    law("a right stream ends, and one with a wrong check is refused", over == want, s, f"{over}")


def make_request_scripts(scripts):
    """More scripts of a zlib stream, for the counters: a call of
    inflate while the request stands, the dictionary given twice, and
    the window refused when the dictionary is given."""
    more = []
    for s in scripts[::7]:
        d = s.ops[1][1]
        e = R.Script(s.name + "/asked-twice", "zlib", s.stream,
                     [("i", 3, 9, "n"), ("i", len(s.stream), 9, "n"), ("i", 5, 5, "f"), ("i", 0, 0, "n"),
                      ("d", d), ("d", d)] + s.ops[2:], bits=s.bits)
        e.expect = dict(s.expect, dict=d)
        more.append(e)
        e = R.Script(s.name + "/no-memory", "zlib", s.stream,
                     [("i", len(s.stream), 9, "n"), ("d", d), ("i", len(s.stream), 99, "n"), ("i", 0, 0, "f")],
                     refuse=2, bits=s.bits)
        e.expect = dict(s.expect, dict=d)
        more.append(e)
    return more


def check_counters(s, answers, got):
    """The counters of a zlib stream, at every call, wherever it stands."""
    data, d = s.expect["data"], s.expect["dict"]
    ident = zlib.adler32(d)
    law("10: every call has its answer", len(answers) == len(s.ops), s)
    if len(answers) != len(s.ops):
        return
    header = 0 if WRONG == "the-header-not-counted" else 6
    pos, written, phase = 0, 0, "open"
    # Which request for memory comes next, counted from 1 with
    # inflateInit2's; whether the window is made; and adler as the
    # stream last reported it, which is 1 when a zlib stream is made.
    number, window, last_adler = 2, False, 1
    for op, ans in zip(s.ops, answers):
        if op[0] == "d":
            _, ret, req, ad = ans
            # What is expected is worked out from where the stream
            # stands, and the stream is moved on by that, not by what
            # the call answered.  Until 2026-12-28 it was moved on by
            # the answer, and a changed answer passed: the
            # collaborator's review of that day showed it.
            if phase in ("asked", "taken") and zlib.adler32(op[1]) == ident:
                want_req = 0 if window else 1
                refused = want_req == 1 and number == s.refuse
                want_ret = -4 if refused else 0
                if want_req and not refused:
                    window = True
                phase = "dead" if refused else "taken"
            else:
                want_req = 0
                want_ret = -3 if phase in ("asked", "taken") else -2
            number += want_req
            law("a dictionary given: the code and the request for memory are what the place and the allocator settle",
                ret == want_ret and req == want_req, s, f"{phase} {ans}, expected {want_ret} with {want_req}")
            law("a dictionary given leaves adler as it was", ad == last_adler, s, f"{phase} {ans}, was {last_adler:08x}")
            continue
        _, ret, used, wrote, req, tin, tout, ad = ans
        last_adler = ad
        why = f"{phase} {op} {ans} at {pos}, {written} written"
        if phase == "dead":
            law("10: dead: Z_MEM_ERROR and nothing done or asked for; total_in 6, total_out 0, adler the identifier",
                ret == -4 and used == 0 and wrote == 0 and req == 0 and tin == header and tout == 0 and ad == ident,
                s, why)
            continue
        pos += used
        written += wrote
        if phase in ("open", "asked"):
            if ret == 2:
                law("10: Z_NEED_DICT, the first time and again: total_in 6, total_out 0, adler the identifier",
                    tin == header and tout == 0 and ad == ident and pos == 6 and req == 0, s, why)
                phase = "asked"
            else:
                law("10: before the request: Z_OK, and total_in and total_out are what was used and written",
                    ret == 0 and phase == "open" and tin == pos and tout == written, s, why)
            continue
        phase = "going"
        law("10: after the dictionary: total_in is 6 and what the calls since have used, total_out what they have written",
            tin == pos - 6 + header and tout == written, s, why)
        before = d if WRONG == "adler-with-the-dictionary" else b""
        law("10: after the dictionary: adler is the Adler-32 of what the calls since have written",
            ad == zlib.adler32(before + got[:written]) and got[:written] == data[:written], s, why)


def make_raw_scripts():
    scripts = []
    for cw in range(9, 16):
        size = 1 << cw
        for ds in (0, 3, 300, size + 300):
            for n in (0, 1, 60, 3000):
                for level in (9, 1, 0):
                    r = random.Random(f"r{cw}/{ds}/{n}/{level}")
                    d = R.text(ds, r) if ds else b""
                    data = R.from_dictionary(d, n, r) if ds else R.text(n, r)

                    def comp():
                        if ds:
                            return zlib.compressobj(level, zlib.DEFLATED, -cw, zdict=d)
                        return zlib.compressobj(level, zlib.DEFLATED, -cw)
                    c = comp()
                    z = c.compress(data) + c.flush()
                    c = comp()
                    # not ended, and then a block of the kind that there is not
                    cut = c.compress(data) + c.flush(zlib.Z_SYNC_FLUSH) + b"\x07"
                    junk = bytes(r.randrange(256) for _ in range(50))
                    variants = {"plain": (z, len(z), True), "junk1": (z + b"\x00", len(z), True),
                                "junk50": (z + junk, len(z), True), "again": (z + z, len(z), True),
                                "bad": (cut + junk[:9], len(cut), False)}
                    for vname, (stream, zend, right) in variants.items():
                        for bits in sorted({cw, 15}):
                            for way, ops in ways(len(stream), n, r).items():
                                if bits != 15 and way.startswith(("bytes", "room1", "pieces1", "pieces2")):
                                    continue
                                if level != 9 and way.startswith(("bytes", "pieces1", "pieces2")):
                                    continue
                                tail = [("i", 10, 10, "n"), ("i", 10, 10, "f"), ("i", 0, 0, "s")]
                                s = R.Script(f"r{cw}/d{ds}/n{n}/l{level}/{vname}/b{bits}/{way}", "raw", stream,
                                             [("d", d)] + ops + tail, bits=bits)
                                s.expect = dict(data=data, zend=zend, right=right, memory=True)
                                scripts.append(s)
                    # the window refused when the dictionary is given
                    s = R.Script(f"r{cw}/d{ds}/n{n}/l{level}/no-memory", "raw", z,
                                 [("d", d), ("i", len(z), n + 64, "n"), ("i", len(z), n + 64, "f"),
                                  ("i", 0, 0, "s")], refuse=2, bits=15)
                    s.expect = dict(data=data, zend=len(z), right=True, memory=False)
                    scripts.append(s)
    return scripts


def check_raw(s, answers, got):
    data, zend, right = s.expect["data"], s.expect["zend"], s.expect["right"]
    law("raw: every call has its answer", len(answers) == len(s.ops), s)
    if len(answers) != len(s.ops):
        return
    a0 = answers[0]
    if not s.expect["memory"]:
        law("raw: the window refused when the dictionary is given: Z_MEM_ERROR, one request",
            a0[1] == -4 and a0[2] == 1, s, f"{a0}")
        for ans in answers[1:]:
            law("raw: after that, every call of inflate returns Z_MEM_ERROR and does nothing",
                ans[1] == -4 and ans[2] == 0 and ans[3] == 0 and ans[4] == 0, s, f"{ans}")
            law("raw: 10: dead: total_in and total_out are 0", ans[5] == 0 and ans[6] == 0, s, f"{ans}")
        return
    law("raw: the dictionary given at the start is taken: Z_OK, and the window is asked for, once",
        a0[1] == 0 and a0[2] == (0 if WRONG == "raw-no-window-asked" else 1), s, f"{a0}")
    law("raw: a dictionary given leaves adler as it was, which is 0", a0[3] == 0, s, f"{a0}")
    if a0[1] != 0:
        return
    pos, written, over = 0, 0, None
    for op, ans in zip(s.ops[1:], answers[1:]):
        _, ret, used, wrote, req, tin, tout, ad = ans
        flush = op[3]
        offered = min(op[1], len(s.stream) - pos)
        room = op[2]
        before_pos, before_written = pos, written
        pos += used
        written += wrote
        why = f"{op} {ans} at {before_pos} of {zend}, {before_written} of {len(data)} written"
        counted = len(s.ops[0][1]) if WRONG == "raw-the-dictionary-counted" else 0
        law("raw: 10: total_in is what the calls since the dictionary have used, total_out what they have written",
            tin == pos and tout == written + counted, s, why)
        if over is not None:
            law("raw: over: after Z_STREAM_END or Z_DATA_ERROR every call returns the same and does nothing",
                ret == over and used == 0 and wrote == 0 and req == 0, s, why)
            continue
        law("raw: the codes: Z_OK, Z_BUF_ERROR, Z_STREAM_END or Z_DATA_ERROR", ret in (0, -5, 1, -3), s, why)
        law("raw: no memory is asked for", req == 0, s, why)
        law("raw: bounds: no more used than given, no more written than the room",
            used <= offered and wrote <= room, s, why)
        law("raw: what is written begins the data",
            got[:written] == data[:written] and written <= len(data), s, why)
        law("raw: 4: no byte is used past the end of the stream", pos <= zend, s, why)
        if flush == "f":
            law("raw: 9: with Z_FINISH, never Z_OK", ret != 0, s, why)
        else:
            if ret == 0:
                law("raw: 9: Z_OK only with something used or written", used > 0 or wrote > 0, s, why)
            if ret == -5:
                law("raw: 9: Z_BUF_ERROR, without Z_FINISH, only with nothing used and nothing written",
                    used == 0 and wrote == 0, s, why)
        if ret in (0, -5):
            law("raw: 17: Z_OK or Z_BUF_ERROR: all that was given is used, or all the room is filled",
                used == offered or (wrote == room and WRONG != "raw-stops-short"), s, why)
        if (right and before_pos >= zend and before_written < len(data)
                and (room > 0 or WRONG == "raw-writes-with-no-room")):
            law("raw: 13: all the stream used, some of its data not written, and room: something is written",
                wrote > 0, s, why)
            if flush == "f":
                count["raw:    of those, with Z_FINISH"] += 1
        if right and offered >= zend - before_pos and room >= len(data) - before_written:
            end = len(s.stream) if WRONG == "raw-the-end-takes-what-follows" else zend
            law("raw: the rest of the stream given, with room, whatever follows it: Z_STREAM_END, and none of what follows is used",
                ret == 1 and pos == end and written == len(data), s, why)
            if offered > zend - before_pos:
                count["raw:    of those, with other bytes after the stream in what was given"] += 1
        if ret == 1:
            law("raw: the end: all the stream used and all the data written",
                pos == zend and written == len(data) and right, s, why)
            over = 1
        if ret == -3:
            law("raw: a refusal is of a stream that is wrong: all the data before the wrong block written first",
                (not right) and written == len(data) and pos == zend, s, why)
            over = -3
    law("raw: a right stream ends, and a wrong one is refused", over == (1 if right else -3), s, f"{over}")


def decoded(d, used):
    """What a decoder given the dictionary and then the bytes used writes,
    and the decoder as it then stands; None twice if they begin no
    stream."""
    o = zlib.decompressobj(-15, zdict=d) if d else zlib.decompressobj(-15)
    try:
        return o.decompress(used), o
    except zlib.error:
        return None, None


def check_unread(s, answers):
    """Obligation 24 after a dictionary, for a zlib stream and a raw one."""
    raw = s.kind == "raw"
    d = s.ops[0][1] if raw else s.ops[1][1]
    start = 0 if raw else 6          # the header and the dictionary's identifier
    name = "raw: 24" if raw else "24"
    data, right = s.expect["data"], s.expect["right"]
    pos, written, taken = 0, 0, False
    for op, ans in zip(s.ops, answers):
        if op[0] == "d":
            if taken or ans[1] != 0:
                return               # refused, or given again: nothing is said here
            taken = True
            continue
        offered = min(op[1], len(s.stream) - pos)
        ret, used, wrote = ans[1], ans[2], ans[3]
        pos += used
        written += wrote
        if not taken or ret not in (0, -5) or used >= offered:
            continue
        so_far = s.stream[start:pos]
        if WRONG == "unread-settled-a-byte-earlier":
            so_far = so_far[:-1]
        out, at = decoded(d, so_far)
        why = f"{op} {ans}, used to {pos}, {written} written"
        if out is None:
            count[f"{PREFIX}{name}: input unread, and what was used begins no stream: nothing is said"] += 1
            continue
        if len(out) > written and WRONG != "raw-unread-nothing-waits":
            # The data is known whether or not the stream is right: a
            # wrong check, or a block that is no block, comes after all
            # of it.  Until 2026-12-28 a stream that is not right was
            # counted as holding without a look.
            if written < len(data):
                law(f"{name}: input unread: the bytes used alone give the next byte of the data",
                    out[written] == data[written], s, why)
                if not right:
                    count[f"{PREFIX}   {name}: of those, in a stream that is refused later"] += 1
            else:
                count[f"{PREFIX}{name}: input unread, and all the known data is written: nothing is said"] += 1
        else:
            # Every byte that could come next, not three of them.
            ok = len(out) == written
            for x in range(256):
                try:
                    o2 = at.copy().decompress(bytes([x]))
                except zlib.error:
                    o2 = None
                ok = ok and o2 == bytes([x])
            law(f"{name}: input unread, in a stored block: whatever byte of input comes next is the next byte of the data",
                ok, s, why + f", the decoder writes {len(out)}")


def check_one(s, answers, got):
    """Every check there is for one script's answers."""
    if not shape(s, answers, got):
        return
    if s.kind == "raw":
        check_raw(s, answers, got)
        if s.expect["memory"]:
            check_unread(s, answers)
    else:
        if "/asked-twice" not in s.name and "/no-memory" not in s.name:
            check(s, answers, got)
            if "dict" in s.expect:
                check_unread(s, answers)
        check_counters(s, answers, got)


def main():
    global WRONG
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--zlib", required=True, help="dictcalls, built over pristine zlib")
    parser.add_argument("--wrong-rule", choices=WRONG_RULES,
                        help="check with this rule made wrong: the check has to break")
    args = parser.parse_args()
    WRONG = args.wrong_rule or ""
    raw = WRONG.startswith("raw-")
    global PREFIX
    scripts = [] if raw else make_scripts()
    # the streams of stored blocks: for obligation 24, and with every rule as it is
    stored = make_scripts(level=0) if WRONG in ("", "unread-settled-a-byte-earlier") else []
    for s in scripts + stored:
        s.expect["dict"] = s.ops[1][1]
    more = make_request_scripts(scripts)
    raws = make_raw_scripts() if raw or not WRONG else []
    outs = R.run_all(args.zlib, [s.line() for s in scripts + more + raws + stored])
    assert len(outs) == len(scripts) + len(more) + len(raws) + len(stored)
    calls, stored_calls, first_stored = 0, 0, len(scripts) + len(more) + len(raws)
    for i, (s, o) in enumerate(zip(scripts + more + raws + stored, outs)):
        assert o.split()[0] == s.name
        answers, got = R.parse(o)
        if i < first_stored:
            calls += len(s.ops)
        else:
            PREFIX = "stored: "
            stored_calls += len(s.ops)
        check_one(s, answers, got)
    if args.wrong_rule:
        if broken:
            print(f"after: with the wrong rule {args.wrong_rule} the check breaks, "
                  f"as it should: {sum(v for k, v in count.items() if k.endswith(' BROKEN'))} times")
            return 0
        print(f"after: ERROR with the wrong rule {args.wrong_rule} every rule held")
        return 1
    print(f"after: {len(scripts) + len(more)} scripts of a zlib stream and {len(raws)} of a raw stream, "
          f"{calls} calls of zlib")
    for key in sorted(count):
        print(f"after:   {count[key]:7d}  {key}")
    for b in broken:
        print("after: ERROR broken:", b[:400])
    if broken:
        return 1
    print(f"after: and {len(stored)} scripts of a zlib stream of stored blocks, {stored_calls} calls of zlib, "
          f"counted apart as \"stored:\"")
    print(f"after: passed: every rule held, in {len(scripts) + len(more) + len(raws)} scripts and {calls} calls of zlib")
    return 0


if __name__ == "__main__":
    sys.exit(main())
