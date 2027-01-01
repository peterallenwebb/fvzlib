#!/usr/bin/env python3
"""Compile the two clients against zlib, run them, and check what they return.

Each client is inftrees.c with a main after it.  Its main asks zlib's
inflate_table for tables and returns 0 if everything it reads back is
what the model of the tables says, and the number of the first check
that fails if one does.  So a client that returns 0 here is a test of
the model's answers against zlib's own function, for that client's
codes.

Each client is also run with one check changed to expect something that
is not so, from cversions.py.  It then has to return the number of that
check.  So the checks can fail, and each is the check it is numbered as.

The clients are built with the address and undefined-behaviour
sanitizers, and a report from either fails the run.

Usage: run.py --include DIR --defines "DEFINES" --out DIR
"""
import argparse
import pathlib
import shlex
import subprocess
import sys

from cversions import C_VERSIONS

CFLAGS = ["-O1", "-g", "-fsanitize=address,undefined",
          "-fno-sanitize-recover=all"]
CLIENTS = ["readone", "readtwo"]


def build_and_run(source, binary, include, defines):
    """Returns (what it returned, what it wrote), or an error as text."""
    built = subprocess.run(["cc", *CFLAGS, "-I", str(include), *defines,
                            str(source), "-o", str(binary)],
                           capture_output=True, text=True)
    if built.returncode != 0:
        return None, "does not compile: " + built.stderr.strip()[-400:]
    ran = subprocess.run([str(binary)], capture_output=True, text=True,
                         timeout=60)
    return ran.returncode, (ran.stdout + ran.stderr).strip()


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--include", type=pathlib.Path, required=True)
    parser.add_argument("--defines", default="")
    parser.add_argument("--out", type=pathlib.Path, required=True)
    args = parser.parse_args()
    defines = shlex.split(args.defines)
    include = args.include.resolve()
    args.out.mkdir(parents=True, exist_ok=True)
    here = pathlib.Path(__file__).resolve().parent
    bad = 0
    for client in CLIENTS:
        code, said = build_and_run(here / f"{client}.c", args.out / client,
                                   include, defines)
        if code != 0 or said:
            bad += 1
            print(f"run: ERROR {client}.c returns {code}, and not 0: {said}")
        else:
            print(f"run: {client}.c returns 0")
    ran = 0
    for name, (client, before, after, returns) in C_VERSIONS.items():
        if returns is None:
            continue
        text = (here / f"{client}.c").read_text()
        if text.count(before) != 1:
            bad += 1
            print(f"run: ERROR {name}: the text to change is not found once")
            continue
        source = args.out / f"{name}.c"
        source.write_text(text.replace(before, after))
        code, said = build_and_run(source, args.out / name, include, defines)
        ran += 1
        if code != returns or said:
            bad += 1
            print(f"run: ERROR {name} returns {code}, and not {returns}: "
                  f"{said}")
    if not bad:
        print(f"run: the {len(CLIENTS)} clients return 0, and each of "
              f"{ran} with a check made wrong returns the number of that "
              f"check")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
