#!/usr/bin/env python3
"""Test the model of inflate_table against pristine zlib's.

The lists are the ones gen.py makes, the same every time.  For each:

  tables   the table the model builds is the table zlib's inflate_table
           builds: what is returned, the root, the number of entries,
           and each entry, with the places neither wrote
  decode   the model's table gives what the specification's code reads,
           on bit strings drawn by a fixed seed and on every code
  sort     the work area after zlib's sorting is the one Sort.v says
  reckon   for a complete code, the count of entries as Room.v reckons
           it is the number of entries zlib used

Then the test of the test.  Each wrong version of the model, and of the
sorting, has to be told from zlib.  And the model's own answers, made
wrong on purpose by its driver, have to be refused by each comparison.

zlib is built with the address and undefined-behaviour checkers, and a
report from either stops its program: the test then fails.

Usage: test.py --zlib PROGRAM --programs DIRECTORY --lists COUNT
               --out DIRECTORY --wrong NAME...
"""
import argparse
import pathlib
import subprocess
import sys

BAD = []


def fail(text):
    BAD.append(text)
    print(f"test: ERROR {text}", flush=True)


def lines_of(command, lists, what):
    with open(lists) as given:
        done = subprocess.run(command, stdin=given, capture_output=True,
                              text=True)
    if done.returncode != 0:
        tail = " / ".join(done.stderr.strip().splitlines()[:3])
        fail(f"{what} stopped with {done.returncode}: {tail}")
    return done.stdout.splitlines()


def differing(a, b):
    """How many rows of two answers are not the same."""
    return sum(1 for x, y in zip(a, b) if x != y) + abs(len(a) - len(b))


def complete(lists):
    """The names of the lists that are a complete code, by the sum of
    what each code takes of the codes of 15 bits."""
    names = set()
    with open(lists) as given:
        for row in given:
            name, _, _, lens = row.split()
            lens = [int(x) for x in lens.split(",")]
            if sum(1 << (15 - n) for n in lens if n) == 1 << 15:
                names.add(name)
    return names


def reckoned_wrong(zlib, reckoned, whole):
    """Of the complete codes zlib built a table for: how many the
    reckoning does not give the root and entries zlib used for, how
    many there are, and how many of them have sub-tables.  A row for
    another list, or none for one of these, is counted as wrong."""
    used = {}
    for row in zlib:
        f = row.split(" ", 4)
        if f[1] == "0" and f[0] in whole:
            used[f[0]] = (f[2], f[3])
    said = {}
    for row in reckoned:
        name, root, count = row.split()
        said[name] = (root, count)
    wrong = sum(1 for name in set(used) | set(said)
                if used.get(name) != said.get(name))
    subs = sum(1 for root, count in used.values()
               if int(count) > 1 << int(root))
    return wrong, len(used), subs


def decode_wrong(rows):
    """Sums of what the decode check gave, by word."""
    total = {}
    for row in rows:
        f = row.split()
        for word, n in zip(f[1:16:2], f[2:17:2]):
            total[word] = total.get(word, 0) + int(n)
    return total


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--zlib", required=True)
    parser.add_argument("--programs", type=pathlib.Path, required=True)
    parser.add_argument("--lists", type=int, required=True)
    parser.add_argument("--out", type=pathlib.Path, required=True)
    parser.add_argument("--wrong", nargs="*", default=[])
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    here = pathlib.Path(__file__).resolve().parent
    lists = args.out / "lists.txt"
    with open(lists, "w") as to:
        subprocess.run([sys.executable, "-B", str(here / "gen.py"),
                        str(args.lists)], stdout=to, check=True)
    count = sum(1 for _ in open(lists))
    model = str(args.programs / "right" / "model")

    zlib = lines_of([args.zlib, "table"], lists, "zlib")
    zwork = lines_of([args.zlib, "work"], lists, "zlib, for the work area")
    (args.out / "zlib.txt").write_text("\n".join(zlib) + "\n")
    if len(zlib) != count or len(zwork) != count:
        fail(f"zlib answered {len(zlib)} and {len(zwork)} of {count} lists")
    returned = {}
    entries = subs = 0
    largest = {}
    for row in zlib:
        f = row.split(" ", 4)
        returned[f[1]] = returned.get(f[1], 0) + 1
        if f[1] == "0":
            kind = f[0].split("-")[0]
            entries += int(f[3])
            subs += int(f[3]) > 1 << int(f[2])
            largest[kind] = max(largest.get(kind, 0), int(f[3]))
    print(f"test: {count} lists; zlib returned "
          + ", ".join(f"{k} for {v}" for k, v in sorted(returned.items()))
          + f"; {subs} tables with sub-tables; {entries} entries in all; "
          + "the largest table "
          + ", ".join(f"{v} for {k}" for k, v in sorted(largest.items())))

    # the model against zlib
    tables = lines_of([model, "table"], lists, "the model")
    (args.out / "model.txt").write_text("\n".join(tables) + "\n")
    n = differing(zlib, tables)
    if n:
        fail(f"the model's table is not zlib's on {n} lists")
    else:
        print(f"test: tables: the model's is zlib's on all {count} lists")

    decoded = lines_of([model, "decode"], lists, "the model, decoding")
    total = decode_wrong(decoded)
    if len(decoded) != returned.get("0", 0):
        fail(f"decode answered {len(decoded)} of {returned.get('0', 0)} tables")
    if total.get("differ") or total.get("unwritten") or total.get("codeswrong"):
        fail(f"decode: {total}")
    else:
        print(f"test: decode: {len(decoded)} tables; of the bit strings "
              f"drawn, {total.get('symbol', 0)} read a symbol, "
              f"{total.get('short', 0)} want more bits, "
              f"{total.get('marked', 0)} come to the mark of a bad code, "
              f"{total.get('more', 0)} are bad where the table wants "
              "more; none differs, none comes to a place not written, "
              "and every code gives its symbol's entry")

    work = lines_of([model, "sort"], lists, "the model, sorting")
    n = differing(zwork, work)
    if n:
        fail(f"the work area is not zlib's on {n} lists")
    else:
        print(f"test: sort: the work area is zlib's on all {len(zwork)} "
              "lists")

    reckoned = lines_of([model, "reckon"], lists, "the model, reckoning")
    whole = complete(lists)
    wrong, rows, with_subs = reckoned_wrong(zlib, reckoned, whole)
    if wrong or not rows:
        fail(f"the reckoning is not what zlib used on {wrong} of {rows}")
    else:
        print(f"test: reckon: the count is the entries zlib used on all "
              f"{rows} complete codes, {with_subs} of them with sub-tables")

    # each wrong version has to be told from zlib
    told = 0
    if not args.wrong:
        fail("no wrong version was given")
    for name in args.wrong:
        program = str(args.programs / name / "model")
        if name.startswith("sort-"):
            n = differing(zwork, lines_of([program, "sort"], lists, name))
        else:
            n = differing(zlib, lines_of([program, "table"], lists, name))
        if n == 0:
            fail(f"the wrong version {name} is not told from zlib")
        else:
            told += 1
            print(f"test: wrong version {name}: told from zlib on {n} lists")

    # each comparison has to refuse an answer made wrong
    refused = 0
    for how in ("entry", "used", "root"):
        n = differing(zlib, lines_of([model, "table", how], lists, how))
        refused += n > 0
        if n == 0:
            fail(f"a table made wrong ({how}) is not refused")
    total = decode_wrong(lines_of([model, "decode", "entry"], lists, "entry"))
    refused += total.get("codeswrong", 0) > 0
    if not total.get("codeswrong"):
        fail("a table made wrong is not refused by the decode check")
    for how in ("swap", "short", "spill"):
        n = differing(zwork, lines_of([model, "sort", how], lists, how))
        refused += n > 0
        if n == 0:
            fail(f"a work area made wrong ({how}) is not refused")
    wrong, rows, _ = reckoned_wrong(
        zlib, lines_of([model, "reckon", "more"], lists, "more"), whole)
    refused += wrong == rows and rows > 0
    if wrong != rows:
        fail("a count made wrong is not refused")
    if BAD:
        print(f"test: FAILED, {len(BAD)} errors")
        return 1
    print(f"test: all {told} wrong versions are told from zlib, and all "
          f"{refused} answers made wrong are refused")
    print("test: passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
