#!/usr/bin/env python3
"""Check that the count of zlib's switches names every file translated.

InZlib.v counts the switches of each program that ../forwardjumps
translates, by name.  A file translated there and not named here would be
left uncounted, and nothing else would say so.  This compares the two:
every *_clight.v of the directory has to be counted in the file, as
NAME_clight.prog, and the file may count no other.

Usage: units.py DIRECTORY FILE
       Run after the directory's files are translated.
"""
import pathlib
import re
import sys


def main():
    where, count = pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2])
    translated = {p.stem for p in where.glob("*_clight.v")}
    counted = set(re.findall(r"\b(\w+_clight)\.prog\b", count.read_text()))
    if not translated:
        print(f"units: ERROR no translated file in {where}")
        return 1
    for name in sorted(translated - counted):
        print(f"units: ERROR {name} is translated and {count.name} does "
              f"not count it")
    for name in sorted(counted - translated):
        print(f"units: ERROR {count.name} counts {name}, which is not "
              f"translated in {where}")
    if translated != counted:
        return 1
    print(f"units: {count.name} counts all {len(translated)} files "
          f"translated in {where}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
