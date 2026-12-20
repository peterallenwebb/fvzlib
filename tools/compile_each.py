#!/usr/bin/env python3
"""Compile Rocq files one at a time, and say what each check cost.

A spike that asks how much memory one check holds needs the figure for
each file, not for the build.  This compiles the named files in order
with `rocq compile`, and prints one line for each:

  check: NAME: 12 seconds, 812 MB at most

The memory is the most that the compiler held for that file alone.

With --limit-mb N it fails if any file held more than N MB, after it has
compiled them all.

Usage: tools/compile_each.py --flags "ROCQ FLAGS" [--limit-mb N] NAME...
       (each NAME is a file NAME.v in the current directory)
"""
import argparse
import os
import shlex
import subprocess
import sys
import time


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--flags", default="")
    parser.add_argument("--limit-mb", type=int)
    parser.add_argument("names", nargs="+")
    args = parser.parse_args()
    flags = shlex.split(args.flags)
    over = []
    for name in args.names:
        began = time.time()
        child = subprocess.Popen(["rocq", "compile"] + flags + [name + ".v"])
        # Linux gives the peak of this child and of what it waited for,
        # in kilobytes.
        _, status, usage = os.wait4(child.pid, 0)
        child.returncode = os.waitstatus_to_exitcode(status)
        seconds = round(time.time() - began)
        peak = usage.ru_maxrss // 1024
        if child.returncode:
            print(f"check: ERROR {name} did not compile")
            return 1
        print(f"check: {name}: {seconds} seconds, {peak} MB at most",
              flush=True)
        if args.limit_mb is not None and peak > args.limit_mb:
            over.append((name, peak))
    for name, peak in over:
        print(f"check: ERROR {name} held {peak} MB, more than "
              f"{args.limit_mb} MB")
    return 1 if over else 0


if __name__ == "__main__":
    sys.exit(main())
