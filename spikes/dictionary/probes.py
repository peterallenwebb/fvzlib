#!/usr/bin/env python3
"""Answers of zlib made wrong by hand, which each trial has to refuse.

A trial that passes on zlib shows nothing unless it fails on answers
that are wrong.  The wrong rules of each trial show that its rules can
fail.  This shows that its reading of the answers can: zlib's own
answers to a script are taken, one thing in them is changed, and the
trial that reads them has to report a broken rule.

The collaborator's review of 2026-12-28 made six such changes that the
trials of that day let by.  They are the first six here.  The rest are
the runs the review asked to have refused: a second window after
output, nothing written at the first flush, a stored block of which
half is used, and data that waits not written with Z_FINISH and room.

It uses the scripts and the checks of after.py, held.py, life.py and
free.py, and the program of rules.py."""
import argparse
import subprocess
import sys

import after as A
import free as F
import held as H
import life as L
import rules as R

EXE = ""
# Where each field is in an answer's word: i:RET:USED:WROTE:REQUESTS:...
# and d:RET:REQUESTS:ADLER:WAITS.
RET, USED, WROTE, IREQ = 1, 2, 3, 4
DREQ, DADLER = 2, 3


def run(s, end=False):
    done = subprocess.run([EXE] + (["--end"] if end else []), input=s.line() + "\n",
                          text=True, capture_output=True, check=True)
    return done.stdout.strip()


def changed(line, k, field, value):
    """The line with one field of its k-th answer changed."""
    words = line.split()
    f = words[2 + k].split(":")
    f[field] = str(value)
    words[2 + k] = ":".join(f)
    return " ".join(words)


def moved_on(line, k):
    """The line with what its k-th answer wrote given to the next
    answer instead: the same data, written a call later."""
    words = line.split()
    f, g = words[2 + k].split(":"), words[3 + k].split(":")
    g[WROTE] = str(int(g[WROTE]) + int(f[WROTE]))
    f[WROTE] = "0"
    words[2 + k], words[3 + k] = ":".join(f), ":".join(g)
    return " ".join(words)


def field(line, k, i):
    return line.split()[2 + k].split(":")[i]


def breaks(module, check, s, line):
    """The names of the rules that the check reports broken."""
    module.broken.clear()
    module.count.clear()
    check(s, line)
    return sorted(k[:-len(" BROKEN")] for k in module.count if k.endswith(" BROKEN"))


def after_check(s, line):
    answers, got = R.parse(line)
    A.check_one(s, answers, got)


done = 0
failed = []


def probe(label, module, check, s, line, wrong, rule):
    """zlib's answers pass; the changed ones break a rule whose name
    begins with `rule`."""
    global done
    done += 1
    if breaks(module, check, s, line):
        failed.append(f"{label}: zlib's own answers are refused: {module.broken[:1]}")
        return
    names = breaks(module, check, s, wrong)
    if not any(n.startswith(rule) for n in names):
        failed.append(f"{label}: let by; wanted a break of '{rule}', got {names[:3]}")
        return
    print(f"probes:   refused: {label}")


def first_that(scripts, pick, limit=4000):
    """The first script, with zlib's answers, for which `pick` gives a
    changed line."""
    for s in scripts[:limit]:
        line = run(s)
        wrong = pick(s, line)
        if wrong is not None:
            return s, line, wrong
    return None


def main():
    global EXE
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--zlib", required=True, help="dictcalls, built over pristine zlib")
    EXE = parser.parse_args().zlib

    held = H.make()

    # 1. The first call to a flush says the stream has ended.
    def early_end(s, line):
        k = s.expect["npre"]
        if "to-flush" in s.name and s.kind == "raw" and not s.expect["d"] and field(line, k, RET) == "0":
            return changed(line, k, RET, 1)
    s, line, wrong = first_that([s for s in held if "to-flush" in s.name and s.kind == "raw"
                                 and not s.expect["d"]], early_end)
    probe("held.py: Z_STREAM_END at the first flush", H, H.check, s, line, wrong, "the end:")

    # 2. A call of inflate is left out of a life whose windows still balance.
    x = R.Script("probe/life", "raw", bytes.fromhex("8a002300000000ffff"),
                 [("d", b"XYZ"), ("i", 9, 64, "s"), ("d", b"A")])
    x.refuse = 0
    line = run(x, end=True)
    words = line.split()
    del words[3]
    probe("life.py: a call of inflate left out", L, L.check, x, line, " ".join(words),
          "every thing done has its answer")

    # 3 and 4. After a dictionary of a zlib stream.
    s = next(s for s in A.make_scripts() if "/n60/" in s.name and "/plain/b15/" in s.name)
    s.expect["dict"] = s.ops[1][1]
    line = run(s)
    probe("after.py: adler changed by a dictionary that is taken", A, after_check, s, line,
          changed(line, 1, DADLER, "00000000"), "a dictionary given leaves adler")
    words = line.split()
    words[-1] += "ff"
    probe("after.py: a byte of output more than the calls wrote", A, after_check, s, line, " ".join(words),
          "the data written is as long")

    # 5 and 6. The window refused when the dictionary is given.
    s = A.make_request_scripts([s])[1]
    line = run(s)
    assert field(line, 1, RET) == "-4" and field(line, 2, RET) == "-4", line[:200]
    probe("after.py: memory asked for after the window was refused", A, after_check, s, line,
          changed(line, 2, IREQ, 1), "10: dead")
    probe("after.py: Z_DATA_ERROR where the refused window gives Z_MEM_ERROR", A, after_check, s, line,
          changed(line, 1, RET, -3), "a dictionary given: the code")

    # 7. Nothing is written at the first flush, with room; it comes a call later.
    def silent(s, line):
        k = s.expect["npre"]
        if "to-flush" in s.name and k + 1 < len(s.ops) and field(line, k, RET) == "0" \
                and 0 < int(field(line, k, WROTE)) < s.ops[k][2]:
            wrong = moved_on(line, k)
            if any(n.startswith("25:") for n in breaks(H, H.check, s, wrong)):
                return wrong
    s, line, wrong = first_that([s for s in held if "to-flush" in s.name], silent)
    probe("held.py: nothing written at the first flush, with room", H, H.check, s, line, wrong, "25:")

    # 8. A stored block of which half is used, and none of it written.
    s = next(s for s in held if s.name == "hand/partial-stored-n")
    line = run(s)
    k = s.expect["npre"]
    assert int(field(line, k, WROTE)) > 0, line
    probe("held.py: a stored block half used, and nothing written", H, H.check, s, line, moved_on(line, k), "26:")

    # 9. All the data used, some not written, Z_FINISH and room: nothing written.
    def idle_finish(s, line):
        for k in range(s.expect["npre"], len(s.ops) - 1):
            if s.ops[k][3] == "f" and s.ops[k][2] > 0 and int(field(line, k, WROTE)) > 0:
                wrong = moved_on(line, k)
                if any(n.startswith("13 with Z_FINISH") for n in breaks(H, H.check, s, wrong)):
                    return wrong
    s, line, wrong = first_that([s for s in held if "drain" in s.name], idle_finish)
    probe("held.py: data that waits not written, with Z_FINISH and room", H, H.check, s, line, wrong,
          "13 with Z_FINISH")

    # 10. A second window after output: the life, and the rules of a raw stream.
    line = run(x, end=True)
    probe("life.py: a second window granted, to a second dictionary", L, L.check, x, line,
          changed(line, 2, DREQ, 1), "the window is granted once at most")

    def second_window(s, line):
        seen = False
        for k, op in enumerate(s.ops):
            if op[0] == "d" and seen and s.refuse == 0 and s.ops[0][0] == "d":
                return changed(line, k, DREQ, 1)
            seen = seen or op[0] == "i"
    s, line, wrong = first_that(F.make(), second_window)
    probe("free.py: a second window asked for, after output", F, F.check, s, line, wrong,
          ("after the dictionary of the start", "free, and not refused memory"))

    if failed:
        for f in failed:
            print("probes: ERROR", f[:400])
        return 1
    print(f"probes: passed: {done} changed answers, and each is refused by the trial that reads it")
    return 0


if __name__ == "__main__":
    sys.exit(main())
