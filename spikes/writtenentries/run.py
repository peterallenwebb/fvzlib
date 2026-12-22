#!/usr/bin/env python3
"""Run the test in CompCert's interpreter, in parts, and judge it.

Usage: run.py DIR CASES [--undefine] [--batch N] [--jobs N] [--expect-stop]

DIR holds the decoder's copy, in DIR/z, and the streams, in DIR/CASES.
The test is first built by gcc and run as an ordinary program.  That
gives a line for each stream.  Then the interpreter runs it, some
streams at a time, and must give the same lines and never stop.

--undefine    inflate's tables are made undefined again after
              inflateInit2_ has set its state to zero
--expect-stop the decoder is a damaged one: the interpreter must stop
              with "Undefined behavior" on some stream.  The function it
              stops in is printed.

Prints one line that begins "written:".  Exit status 0 when what was
expected happened.
"""
import concurrent.futures
import pathlib
import re
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent


def option(args, name, default):
    if name in args:
        i = args.index(name)
        value = int(args[i + 1])
        del args[i:i + 2]
        return value
    return default


def main():
    args = sys.argv[1:]
    batch = option(args, "--batch", 12)
    jobs = option(args, "--jobs", 4)
    undefine = "--undefine" in args
    expect_stop = "--expect-stop" in args
    names = [a for a in args if not a.startswith("--")]
    if len(names) != 2:
        sys.exit(__doc__)
    d, cases = pathlib.Path(names[0]).resolve(), names[1]
    flags = ["-I", str(d / "z"), "-I", str(d), "-DCASES_H=\"%s\"" % cases]
    if undefine:
        flags.append("-DUNDEFINE_TABLES")
    test = str(HERE / "test.c")
    count = int(re.search(r"#define NCASES (\d+)",
                          (d / cases).read_text()).group(1))

    # As an ordinary program.  A damaged decoder is not run so: what it
    # would do with memory never written is anyone's guess.
    want = []
    if not expect_stop:
        native = d / ("native-%s%s" % (pathlib.Path(cases).stem,
                                       "-u" if undefine else ""))
        subprocess.run(["gcc", "-O1", "-w"] + flags + ["-o", str(native), test],
                       check=True)
        r = subprocess.run([str(native)], capture_output=True, text=True)
        want = r.stdout.splitlines()
        if r.returncode != 0 or len(want) != count:
            sys.exit("written: ERROR the test fails as an ordinary program")

    # In the interpreter.
    def part(first):
        return subprocess.run(
            ["ccomp", "-interp", "-quiet", "-fall"] + flags +
            ["-DFIRST=%d" % first, "-DLAST=%d" % (first + batch), test],
            capture_output=True, text=True)

    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        results = list(pool.map(part, range(0, count, batch)))
    got, stops = [], []
    for r in results:
        text = r.stdout + r.stderr
        m = re.search(r"Stuck state: in function (\w+)", text)
        if "ERROR: Undefined behavior" in text:
            stops.append(m.group(1) if m else "?")
        elif "Stuck" in text or "ERROR" in text or "Killed" in text:
            sys.exit("written: ERROR the interpreter said:\n" + text[-600:])
        got += [x for x in r.stdout.splitlines() if re.match(r"\w+: [\d ]+$", x)]

    what = "%s%s" % (cases, ", tables undefined after init" if undefine else "")
    if expect_stop:
        if not stops:
            print("written: %s: NOT STOPPED" % what)
            return 1
        print("written: %s: stopped, in %s" % (what, ", ".join(sorted(set(stops)))))
        return 0
    if stops:
        # Nothing more is printed: where it stopped is for whoever runs
        # this to look at, in the interpreter's own output.
        print("written: ERROR %s: the interpreter stopped with undefined "
              "behaviour, in %d of %d parts" % (what, len(stops), len(results)))
        return 1
    if got != want:
        print("written: ERROR %s: the interpreter's lines are not those of "
              "the ordinary program" % what)
        return 1
    valid = sum(1 for x in want if not x.startswith(("bad", "hand")))
    tally = {}
    for x in want:
        if x.startswith(("bad", "hand")):
            code = int(x.split()[1]) - 60
            tally[code] = tally.get(code, 0) + 1
    said = ", ".join("%d times %d" % (n, c) for c, n in sorted(tally.items()))
    print("written: %s: %d valid streams and %d damaged, four ways each, "
          "with no undefined step, and each result as the ordinary "
          "program's (inflate on the damaged: %s)"
          % (what, valid, count - valid, said))
    return 0


sys.exit(main())
