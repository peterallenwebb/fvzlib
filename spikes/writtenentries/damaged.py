#!/usr/bin/env python3
"""Try the test on decoders that do leave something unwritten.

Usage: damaged.py DIR

DIR/z holds the decoder's copy, and DIR/small.h a short list of streams.
Each version below is that copy with one change to inflate_table, and
is run in the interpreter twice: as it is, and with inflate's tables
undefined after init.  The test is of use only if the interpreter stops
on a version that leaves a part of an entry unwritten.  EXPECTED says,
for each version and each of the two runs, the functions it stops in, or
None where it is not expected to stop.

Prints one line for each version, beginning "damaged:".
"""
import concurrent.futures
import pathlib
import re
import shutil
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent

VERSIONS = [
    ("D1", "no code at all: the value of the entry is not set",
     "        here.bits = (unsigned char)1;\n"
     "        here.val = (unsigned short)0;\n",
     "        here.bits = (unsigned char)1;\n"),
    ("D2", "an entry is written at one place and not at each it belongs",
     "            COPY_CODE(next[(huff >> drop) + fill], here);\n"
     "        } while (fill != 0);",
     "            COPY_CODE(next[(huff >> drop) + fill], here);\n"
     "        } while (0);"),
    ("D3", "a code of one bit: the value of the other entry is not set",
     "        here.bits = (unsigned char)(len - drop);\n"
     "        here.val = (unsigned short)0;\n",
     "        here.bits = (unsigned char)(len - drop);\n"),
    ("D4", "the entry that points to a second table is given no value",
     "            (*table)[low].val = (unsigned short)(next - *table);\n", ""),
    ("D5", "a code of one bit: the other entry is not written",
     "        COPY_CODE(next[huff], here);\n", "        (void)here;\n"),
    ("D6", "no code at all: the second entry is not written",
     "        { code *t_ = (*table)++; COPY_CODE(*t_, here); }\n        *bits",
     "        (*table)++;\n        *bits"),
]

# As it is, and with inflate's tables undefined after init.
EXPECTED = {
    "D1": ("inflate_table", "inflate_table"),
    "D2": ("inflateBack", "inflate"),
    "D3": (None, None),
    "D4": ("inflate_fast", "inflate_fast"),
    "D5": ("inflateBack", "inflate"),
    "D6": ("inflateBack", "inflate"),
}


def run(d, undefine):
    r = subprocess.run(
        ["python3", "-B", str(HERE / "run.py"), str(d), "small.h",
         "--batch", "1000", "--jobs", "1", "--expect-stop"]
        + (["--undefine"] if undefine else []),
        capture_output=True, text=True)
    m = re.search(r"stopped, in (\w+)", r.stdout)
    if m:
        return m.group(1)
    if "NOT STOPPED" in r.stdout:
        return None
    sys.exit("damaged: ERROR\n" + r.stdout + r.stderr)


def main():
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    top = pathlib.Path(sys.argv[1]).resolve()
    work = []
    for name, what, old, new in VERSIONS:
        d = top / "damaged" / name
        if d.exists():
            shutil.rmtree(d)
        shutil.copytree(top / "z", d / "z")
        shutil.copy(top / "small.h", d / "small.h")
        src = (d / "z" / "inftrees.c").read_text()
        if src.count(old) != 1:
            sys.exit("damaged: %s: the text to change is there %d times"
                     % (name, src.count(old)))
        (d / "z" / "inftrees.c").write_text(src.replace(old, new))
        work += [(d, False), (d, True)]
    with concurrent.futures.ThreadPoolExecutor(4) as pool:
        got = list(pool.map(lambda w: run(*w), work))
    status = 0
    for i, (name, what, _, _) in enumerate(VERSIONS):
        pair = (got[2 * i], got[2 * i + 1])
        said = "; ".join(
            "%s: %s" % (how, "stops in " + f if f else "does not stop")
            for how, f in zip(("as it is", "tables undefined after init"), pair))
        ok = pair == EXPECTED[name]
        if not ok:
            status = 1
        print("damaged: %s%s, %s.  %s" % ("" if ok else "ERROR not as expected: ",
                                         name, what, said))
    return status


sys.exit(main())
