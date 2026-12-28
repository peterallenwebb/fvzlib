"""The function with a dictionary against pristine zlib, script by script.

A script is calls of inflate and of inflateSetDictionary, in any order,
on one stream, with an allocator that may refuse one request.  Each
script is run on zlib, built with the checkers, and on the function
written out from Rocq, and what every call gives is compared: the
return value, the bytes used and written, whether memory was asked for,
the two counters and adler; and the data.

The scripts are those of rules.py, and others made here in which
dictionaries are given at any time, right ones and others, between
calls cut at random.  Nothing is expected of those but that zlib and the
function answer alike.

Where the function answers nothing, the script is compared up to that
call and counted apart.

The trial has to tell wrong versions of the function from zlib: each
--wrong NAME=PROGRAM must differ from zlib in a script."""
import argparse
import collections
import random
import sys
import time
import zlib

import rules
from rules import adler, bits_fixed, from_dictionary, hexs, stored, text


def mid_scripts(count):
    """Dictionaries given at any time."""
    lines = []
    for i in range(count):
        r = random.Random(f"mid/{i}")
        ds = r.choice([1, 5, 30, 300, 2000])
        n = r.choice([1, 60, 400, 3000])
        d = text(ds, r)
        data = from_dictionary(d, n, r)
        kind = r.choice(["raw", "raw", "zlib"])
        c = zlib.compressobj(r.choice([1, 9]), zlib.DEFLATED, -15 if kind == "raw" else 15, zdict=d)
        z = c.compress(data) + c.flush()
        if r.random() < 0.15:            # a bit of the stream changed
            at = r.randrange(len(z))
            z = z[:at] + bytes([z[at] ^ (1 << r.randrange(8))]) + z[at + 1:]
        roomy = r.random() < 0.5         # rooms that seldom cut a copy
        ops = []
        for _ in range(r.randint(1, 60)):
            room = r.randint(300, 4000) if roomy else r.randint(0, 60)
            ops.append(f"i:{r.randint(0, 40)}:{room}:{r.choice('nnsf' if r.random() < 0.2 else 'nns')}")
        ops.append(f"i:{len(z)}:{n + 64}:{r.choice('nf')}")
        ops.append(f"i:{len(z)}:{n + 64}:n")
        others = [d, d, d[len(d) // 2:], text(r.randint(1, 50), r), b"", d + d[:5]]
        for _ in range(r.randint(1, 3)):
            ops.insert(r.randint(0, len(ops) - 1), "d:" + hexs(r.choice(others)))
        if kind == "zlib" and r.random() < 0.7:
            # where the request for a dictionary is likely to stand
            ops.insert(0, f"i:{len(z)}:{n + 64}:n")
            ops.insert(1, "d:" + hexs(r.choice(others)))
        refuse = r.choice([0, 0, 0, 0, 2, 3])
        lines.append(f"any-time/{i}/{kind} {kind} {hexs(z)} {refuse} {','.join(ops)}")
    return lines


def hand_scripts():
    """Streams written by hand.  Every run has them."""
    lines = []
    # a raw stream whose copy reaches further back than there is data,
    # with and without room, and a dictionary given before or after
    for dist in (4, 6, 10):
        for room in (0, 1, 64):
            for dic in (b"XYZ", b"0123456789"):
                z = stored(b"abc") + bits_fixed([(3, dist)])
                lines.append(f"hand/far/{dist}/{room}/{len(dic)} raw {hexs(z)} 0 "
                             f"i:64:3:n,i:64:{room}:n,d:{hexs(dic)},i:64:64:n,i:64:64:n")
                lines.append(f"hand/far-before/{dist}/{room}/{len(dic)} raw {hexs(z)} 0 "
                             f"i:5:3:n,d:{hexs(dic)},i:64:{room}:n,i:64:64:n,i:64:64:n")
    # a zlib stream whose first copy reaches further back than one
    # dictionary: it decodes only if the dictionary is given twice
    d = b"abcdef"
    for dist, want in ((9, b"def"), (12, b"abc"), (4, b"cde")):
        z = (bytes([0x78, 0xbb]) + adler(d).to_bytes(4, "big") + bits_fixed([(3, dist)])
             + adler(want).to_bytes(4, "big"))
        for times in (1, 2, 3):
            lines.append(f"hand/twice/{dist}/{times} zlib {hexs(z)} 0 i:64:64:n,"
                         + ",".join(["d:" + hexs(d)] * times) + ",i:64:64:n,i:64:64:n")
    # the runs kept as examples in DRules.v
    asks = bytes([120, 187, 8, 30, 2, 86, 3, 50, 0, 2, 95, 1, 48])
    six_back = bytes([0, 3, 0, 252, 255, 97, 98, 99, 3, 146, 0])
    dd, xyz = "d:" + hexs(d), "d:" + hexs(b"XYZ")
    for name, kind, z, refuse, ops in (
            ("given-once", "zlib", asks, 0, f"i:64:64:n,{dd},i:64:64:n"),
            ("given-twice", "zlib", asks, 0, f"i:64:64:n,{dd},{dd},i:64:64:n"),
            ("a-wrong-one-then-the-right-one", "zlib", asks, 0,
             f"{dd},i:64:64:n,d:61,i:64:64:n,{dd},{dd},i:64:64:n,{dd}"),
            ("memory-refused", "zlib", asks, 2, f"i:64:64:n,{dd},i:64:64:n,{dd}"),
            ("a-raw-stream-alone", "raw", six_back, 0, "i:64:64:n"),
            ("a-raw-stream-given-one-between", "raw", six_back, 0, f"i:8:64:n,{xyz},i:64:64:n"),
            ("a-raw-stream-given-one-first", "raw", six_back, 0, f"{xyz},i:64:64:n"),
            ("a-cut-copy-is-left-out", "raw", six_back, 0, f"{xyz},i:64:4:n,{xyz}")):
        lines.append(f"hand/kept/{name} {kind} {hexs(z)} {refuse} {ops}")
    # the run kept as an example in DAnswers.v: one dictionary, and the
    # stream ends
    one = bytes([120, 187, 8, 30, 2, 86, 3, 34, 0, 2, 95, 1, 48])
    lines.append(f"hand/kept/one-dictionary zlib {hexs(one)} 0 i:64:64:n,{dd},i:64:64:n")
    # six scripts from the review of 2026-12-27, of a raw stream given a
    # dictionary where data waits or after it has failed
    for name, z, refuse, ops in (
            # a literal waits for room: the function answers nothing
            ("a-literal-waits", "730400", 0, "i:3:0:n,d:58,i:3:8:n"),
            # the same, and the dictionary's request for memory is refused
            ("a-literal-waits-memory-refused", "730400", 2, "i:3:0:n,d:58,i:3:8:n"),
            # memory was refused with a copy cut by the room: the stream is
            # dead, takes the dictionary and stays dead
            ("dead-with-a-copy-cut", "73940600", 2, "i:4:1:n,d:5859,i:4:8:n"),
            # a copy from too far back was refused: the stream takes the
            # dictionary and still answers Z_DATA_ERROR
            ("after-bad-data", "000300fcff616263039200", 0,
             "i:64:3:n,i:64:1:n,d:58595a,i:64:64:n"),
            # a copy cut by the room, and a dictionary then
            ("a-copy-cut", "000300fcff616263039200", 0,
             "d:58595a,i:64:4:n,d:58595a,i:64:64:n"),
            # a copy from too far back waits, and a dictionary brings it
            # within reach
            ("a-far-copy-waits", "000300fcff616263039200", 0,
             "i:64:3:n,d:58595a,i:64:64:n")):
        lines.append(f"hand/review/{name} raw {z} {refuse} {ops}")
    return lines


# The most bytes of data and dictionary, counted once for each call, that
# a script may have and still be run on the function.
HEAVY = 6000000


def weight(line, zlib_answer):
    """The bytes of data and dictionary of a script, times its calls."""
    ops = line.split()[4].split(",")
    data = zlib_answer.split()[-1]
    size = 0 if data == "-" else len(data) // 2
    size += sum((len(o) - 2) // 2 for o in ops if o[0] == "d" and o != "d:-")
    return len(ops) * (size + 1)


def answers_of(zlib_line):
    """A line of dictcalls: its words with the mark taken off each
    dictionary's answer, and the marks, one for each call."""
    words, marks = [], []
    for w in zlib_line.split():
        f = w.split(":")
        if f[0] == "d" and len(f) == 5:
            words.append(":".join(f[:4]))
            marks.append(f[4])
        else:
            words.append(w)
            if f[0] == "i":
                marks.append("-")
    return words, marks


def well_formed(script, zlib_line):
    """Whether zlib's line is the script's: its name, and one answer to
    each call."""
    words = script.split()
    ops = words[4].split(",")
    zw, marks = answers_of(zlib_line)
    return (len(zw) == len(ops) + 3 and zw[0] == words[0] and zw[1] == "init:0"
            and len(marks) == len(ops)
            and all(a.split(":")[0] == o[0] for a, o in zip(zw[2:-1], ops)))


def same(script, z, m):
    """Whether the function's line is zlib's.  None if it is, or what is
    wrong.  And whether the function stopped, answering nothing.

    The function may answer nothing at one place only: a dictionary
    given to a raw stream where zlib's own state says a literal or a
    copy is not yet written out.  There it has to: a place of that kind
    where it answers, or a stop anywhere else, is a difference.  Before
    the stop every answer has to be zlib's, and the data it wrote has to
    be the start of zlib's."""
    words = script.split()
    ops = words[4].split(",")
    if not well_formed(script, z):
        return "zlib's line is not the script's", False
    zw, marks = answers_of(z)
    mw = m.split()
    if not mw or mw[0] != words[0]:
        return "the function's line is not the script's", False
    first_wait = next((i for i, k in enumerate(marks) if k == "w"), None)
    if "?" not in mw:
        if first_wait is not None:
            return f"the function answers call {first_wait + 1}, where data waits", False
        if mw != zw:
            return "an answer differs", False
        return None, False
    at = mw.index("?") - 2                      # the call it stopped at
    if len(mw) != at + 4:
        return "there are answers after the stop", True
    if at != first_wait:
        return f"the function stops at call {at + 1}, where no data waits", True
    if not words[1].startswith("raw") or ops[at][0] != "d":
        return "the function stops at what is not a raw stream's dictionary", True
    if mw[:at + 2] != zw[:at + 2]:
        return "an answer before the stop differs", True
    wrote = sum(int(a.split(":")[3]) for a in zw[2:at + 2] if a[0] == "i")
    start = zw[-1][:2 * wrote] if wrote else "-"
    if mw[-1] != start:
        return "the data written before the stop differs", True
    return None, True


def compare(lines, zl, md):
    """Counts, and the scripts that differ."""
    assert len(lines) == len(zl) == len(md)
    count = collections.Counter()
    different = []
    for script, z, m in zip(lines, zl, md):
        words = script.split()
        ops = words[4].split(",")
        wrong, stopped = same(script, z, m)
        if wrong:
            different.append((script, z.split(), m.split(), wrong))
        zw, _ = answers_of(z)
        count["scripts"] += 1
        count[f"scripts of a {words[1]} stream"] += 1
        if words[3] != "0":
            count["scripts where a refusal of memory was set"] += 1
        if any(a.split(":")[1] == "-4" for a in zw[2:-1]):
            count["scripts where zlib returned Z_MEM_ERROR"] += 1
        upto = len(ops)
        if stopped and not wrong:
            upto = m.split().index("?") - 2
            count["scripts compared up to a stop"] += 1
            count["calls not compared, at and after a stop"] += len(ops) - upto
            count["calls compared before a stop"] += upto
            wrote = sum(int(a.split(":")[3]) for a in zw[2:upto + 2] if a[0] == "i")
            count["bytes of data compared before a stop"] += wrote
            if wrote:
                count["scripts compared up to a stop, with data written"] += 1
        elif not wrong:
            count["scripts compared whole"] += 1
            count["calls compared in scripts compared whole"] += len(ops)
        if wrong:
            continue
        for w in zw[2:upto + 2]:
            f = w.split(":")
            count["calls compared"] += 1
            if f[0] == "d":
                count["calls of inflateSetDictionary compared"] += 1
                count[f"inflateSetDictionary returned {f[1]}"] += 1
                if f[2] != "0":
                    count["inflateSetDictionary asked for memory"] += 1
            else:
                count["calls of inflate compared"] += 1
                count[f"inflate returned {f[1]}"] += 1
    return count, different


def self_test():
    """The comparison is tried on answers changed by hand: each has to
    be refused, and the answers as they were accepted.  The lines are
    zlib's and the function's for two scripts, kept here."""
    raw = "pend raw 000300fcff616263039200 0 d:58595a,i:64:4:n,d:58595a,i:64:64:n"
    raw_z = ("pend init:0 d:0:1:00000000:- i:0:10:4:0:10:4:00000000 d:0:0:00000000:w "
             "i:1:1:2:0:11:6:00000000 616263586263")
    raw_m = "pend init:0 d:0:1:00000000 i:0:10:4:0:10:4:00000000 ? 61626358"
    wrapped = "after zlib 78bb081e0256 0 i:6:64:n,d:616263646566,i:0:64:n"
    wrapped_z = "after init:0 i:2:6:0:0:6:0:081e0256 d:0:1:081e0256:- i:-5:0:0:0:6:0:00000001 -"
    wrapped_m = " ".join(answers_of(wrapped_z)[0])
    for script, z, m in ((raw, raw_z, raw_m), (wrapped, wrapped_z, wrapped_m)):
        wrong, _ = same(script, z, m)
        if wrong:
            sys.exit(f"dtrial: ERROR self-test: the answers as they were are refused: {wrong}")
    changed = {
        "a byte of the data written before the stop":
            (raw, raw_z, raw_m.replace("? 61626358", "? ff626358")),
        "a stop before the first call":
            (raw, raw_z, "pend init:0 ? -"),
        "an answer where data waits":
            (raw, raw_z, " ".join(answers_of(raw_z)[0])),
        "an answer after the stop":
            (raw, raw_z, raw_m.replace("? ", "? i:1:1:2:0:11:6:00000000 ")),
        "an answer before the stop":
            (raw, raw_z, raw_m.replace("i:0:10:4:0", "i:0:10:4:1")),
        "a stop at a zlib stream's first call":
            (wrapped, wrapped_z, "after init:0 ? -"),
        "a stop at a zlib stream's dictionary":
            (wrapped, wrapped_z, "after init:0 i:2:6:0:0:6:0:081e0256 ? -"),
        "a last answer missing":
            (wrapped, wrapped_z, " ".join(wrapped_m.split()[:-2] + ["-"])),
        "a last answer missing in zlib's line":
            (wrapped, " ".join(wrapped_z.split()[:-2] + ["-"]),
             " ".join(wrapped_m.split()[:-2] + ["-"])),
        "another script's name":
            (wrapped, wrapped_z, wrapped_m.replace("after", "before")),
    }
    for what, (script, z, m) in changed.items():
        wrong, _ = same(script, z, m)
        if not wrong:
            sys.exit(f"dtrial: ERROR self-test: the comparison accepts {what}")
    print(f"dtrial: self-test: the comparison refuses each of {len(changed)} changed answers")


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--zlib", required=True)
    parser.add_argument("--model", required=True)
    parser.add_argument("--wrong", action="append", default=[], metavar="NAME=PROGRAM")
    parser.add_argument("--share", type=int, default=1, help="one script in this many")
    parser.add_argument("--small", action="store_true",
                        help="leave out the data of 70,000 bytes and the longest dictionaries")
    parser.add_argument("--any-time", type=int, default=4000, help="how many scripts made here")
    parser.add_argument("--wrong-scripts", type=int, default=500,
                        help="how many scripts each wrong version is run on")
    parser.add_argument("--stops", type=int,
                        help="how many scripts the function answers only up to a stop: "
                             "the trial fails at any other number")
    args = parser.parse_args()
    self_test()
    made = (rules.make_scripts((1, 5, 30, 300, 5000), (0, 1, 60, 3000)) if args.small
            else rules.make_scripts())
    lines = [s.line() for s in made] + mid_scripts(args.any_time)
    total = len(lines)
    if args.share > 1:
        pick = sorted(random.Random(0).sample(range(total), total // args.share))
        lines = [lines[i] for i in pick]
    lines += hand_scripts()
    print(f"dtrial: {len(lines)} scripts of {total + len(hand_scripts())}: one in {args.share} of "
          f"those made, and every one written by hand")
    start = time.time()
    zl = rules.run_all(args.zlib, lines)
    # every script has its line, with an answer to each call: checked of
    # all of them, before any is left out
    assert len(zl) == len(lines)
    for line, z in zip(lines, zl):
        if not well_formed(line, z):
            print(f"dtrial: ERROR zlib's line is not the script's: {line[:80]}")
            return 1
    # The function as written out from Rocq works the Adler-32 of all the
    # data out again at each call.  Scripts of many calls on long data
    # would take hours, so they are left out, and counted.
    keep = [i for i, (line, z) in enumerate(zip(lines, zl)) if weight(line, z) <= HEAVY]
    left_out = len(lines) - len(keep)
    hand_kept = sum(1 for i in keep if i >= len(lines) - len(hand_scripts()))
    assert hand_kept == len(hand_scripts())
    lines, zl = [lines[i] for i in keep], [zl[i] for i in keep]
    print(f"dtrial: {left_out} scripts left out of the function's run: more than "
          f"{HEAVY} bytes of data and dictionary, counted once for each call")
    md = rules.run_all(args.model, lines)
    assert len(zl) == len(md) == len(lines)
    count, different = compare(lines, zl, md)
    for key in sorted(count, key=lambda k: k.strip()):
        print(f"dtrial:   {key}: {count[key]}")
    for script, zw, mw, wrong in different[:12]:
        print(f"dtrial: ERROR {zw[0]}: {wrong}")
        for i, (a, b) in enumerate(zip(answers_of(" ".join(zw))[0], mw)):
            if a != b:
                print(f"dtrial:   at call {i - 1}: zlib {a[:90]}, the function {b[:90]}")
                break
    print(f"dtrial: {count['scripts']} scripts, {count['calls compared']} calls compared, "
          f"{len(different)} scripts different, in {time.time() - start:.0f} s")
    bad = bool(different)
    # The scripts where the function answers nothing are a known set.
    # More of them, or fewer, is a change to look at before it passes.
    stops = count["scripts compared up to a stop"]
    if args.stops is not None and stops != args.stops:
        print(f"dtrial: ERROR the function answers only up to a stop in {stops} scripts, "
              f"and {args.stops} are expected")
        bad = True
    # each wrong version, on a sample by a fixed seed and the scripts by hand
    hand = len(hand_scripts())
    body = len(lines) - hand
    pick = sorted(random.Random(1).sample(range(body), min(body, args.wrong_scripts)))
    few = [lines[i] for i in pick] + lines[body:]
    few_zlib = [zl[i] for i in pick] + zl[body:]
    for item in args.wrong:
        name, program = item.split("=", 1)
        out = rules.run_all(program, few)
        if len(out) != len(few):
            print(f"dtrial: ERROR the wrong version {name} did not answer every script")
            return 1
        _, diff = compare(few, few_zlib, out)
        print(f"dtrial: wrong version {name}: differs from zlib in {len(diff)} of {len(few)} scripts")
        if not diff:
            print(f"dtrial: ERROR the trial does not tell the wrong version {name} from zlib")
            bad = True
    if bad:
        return 1
    print(f"dtrial: passed: {count['scripts']} scripts, {count['calls compared']} calls, none different "
          f"from zlib; {len(args.wrong)} wrong versions each told from zlib")
    return 0


if __name__ == "__main__":
    sys.exit(main())
