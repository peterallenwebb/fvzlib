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

Before anything is compared, every answer is checked to be an answer:
one row for each list it is owed for, under that list's name and in the
lists' order, with every word it should have.  A decode row has its ten
words in place, numbers that are numbers, the 50 draws accounted for,
the places not written that zlib's table has, and none of its three
counts of what is wrong above nought.  An answer that is not an answer
is an error of its own, and nothing is concluded from it.  The
collaborator's review of 2026-12-30 took every result out of the decode
rows and the test passed: it had summed whatever words were there.

Then the test of the test.  Each wrong version of the model, and of the
sorting, has to be told from zlib, by an answer that is an answer.  The
model's own answers, made wrong on purpose by its driver, have to be
refused by each comparison.  And answers spoiled here, a row missing,
twice, cut short, under another name or with a word changed, have to be
refused by the checks of what an answer is.

zlib is built with the address and undefined-behaviour checkers, and a
report from either stops its program: the test then fails.

Usage: test.py --zlib PROGRAM --programs DIRECTORY --lists COUNT
               --out DIRECTORY --wrong NAME...
"""
import argparse
import pathlib
import re
import subprocess
import sys

BAD = []

DRAWS = 50
LABELS = ["symbol", "short", "marked", "more", "differ", "unwritten",
          "codeswrong", "holes", "full", "single"]
ENTRIES = re.compile(r"(?:-|\d+:\d+:\d+)(?: (?:-|\d+:\d+:\d+))*\Z")
WORK = re.compile(r"\d+(?:,\d+)*\Z")
# the roots inflate asks for, and the longest length it can pass
ASKED = {"codes": (7, 7), "lens": (9, 15), "dists": (6, 15)}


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


def read_lists(path):
    """(name, type, root, lengths) of each list, in order."""
    out = []
    with open(path) as given:
        for row in given:
            name, ty, bits, lens = row.split()
            out.append((name, ty, int(bits), [int(x) for x in lens.split(",")]))
    return out


def is_complete(lens):
    """A complete code, by the sum of what each code takes of the codes
    of 15 bits."""
    return sum(1 << (15 - n) for n in lens if n) == 1 << 15


def beyond(ty, bits, lens):
    """Why inflate's own calls do not pass this list, or None.  Such
    lists test the builder; they say nothing of what a stream can make
    inflate do."""
    if (ty, bits, len(lens)) in (("lens", 9, 288), ("dists", 5, 32)):
        return None                         # the fixed tables
    root, longest = ASKED[ty]
    if bits != root:
        return "another root"
    if max(lens) > longest:
        return "a code length above 7 bits"
    if ty == "lens" and lens[256] == 0:
        return "no end-of-block code"
    return None


def some(problems):
    return "; ".join(problems[:3]) + (f"; and {len(problems) - 3} more"
                                       if len(problems) > 3 else "")


def named(rows, names, problems):
    """The rows paired with the names they are owed for.  Anything else
    is a problem: too few, too many, out of order, twice, another's."""
    if len(rows) != len(names):
        problems.append(f"{len(rows)} rows for {len(names)} lists")
    for i, (row, name) in enumerate(zip(rows, names)):
        if row.split(" ", 1)[0] != name:
            problems.append(f"row {i + 1} is {row[:40]!r}, not {name}'s")
            return []
    return list(zip(rows, names))


def table_problems(rows, names, entries=True):
    """What keeps the rows from being tables for the names: `NAME RET`,
    or `NAME 0 ROOT USED` and USED entries.  With `entries` each entry is
    read; without, they are counted, and a wrong version may be stuck."""
    problems = []
    for row, name in named(rows, names, problems):
        f = row.split(" ", 4)
        if len(f) == 2 and f[1] in (("1", "-1") if entries else ("1", "-1", "STUCK")):
            continue
        if not (len(f) >= 4 and f[1] == "0" and f[2].isdigit() and f[3].isdigit()):
            problems.append(f"{name}: not a table's row")
            continue
        tail = f[4] if len(f) == 5 else ""
        if (tail.count(" ") + 1 if tail else 0) != int(f[3]):
            problems.append(f"{name}: not the {f[3]} entries it says")
        elif entries and tail and not ENTRIES.match(tail):
            problems.append(f"{name}: an entry that is not one")
    return problems


def work_problems(rows, lists):
    """What keeps the rows from being work areas: `NAME -1`, or
    `NAME RET` and a number for each length."""
    problems = []
    names = [l[0] for l in lists]
    for (row, name), l in zip(named(rows, names, problems), lists):
        f = row.split(" ")
        if len(f) == 2 and f[1] == "-1":
            continue
        if not (len(f) == 3 and f[1] in ("0", "1", "STUCK") and WORK.match(f[2])
                and f[2].count(",") + 1 == len(l[3])):
            problems.append(f"{name}: not a work area's row")
    return problems


def decode_problems(rows, built, whole, holes, clean=True):
    """What keeps the rows from being the decode check's, one for each
    table built, and the sums of its eight counts.  With `clean`, a row
    that counts anything wrong is a problem too."""
    problems = []
    total = dict.fromkeys(LABELS[:8], 0)
    for row, name in named(rows, built, problems):
        f = row.split(" ")
        if len(f) != 21 or f[1::2] != LABELS:
            problems.append(f"{name}: not the ten words of a decode row")
            continue
        if not all(x.isdigit() for x in f[2:17:2]):
            problems.append(f"{name}: a count that is not a number")
            continue
        if f[18] not in ("true", "false") or f[20] not in ("true", "false"):
            problems.append(f"{name}: a word that is neither true nor false")
            continue
        c = [int(x) for x in f[2:17:2]]
        if sum(c[:6]) != DRAWS:
            problems.append(f"{name}: {sum(c[:6])} draws accounted for, not {DRAWS}")
        if c[7] != holes[name]:
            problems.append(f"{name}: {c[7]} places not written where zlib's "
                            f"table has {holes[name]}")
        if f[18] != ("true" if name in whole else "false"):
            problems.append(f"{name}: says a complete code where it is not, or not where it is")
        if clean and (c[4] or c[5] or c[6]):
            problems.append(f"{name}: differ {c[4]}, unwritten {c[5]}, codeswrong {c[6]}")
        for word, n in zip(LABELS[:8], c):
            total[word] += n
    return problems, total


def reckon_problems(rows, owed):
    """What keeps the rows from being the reckoning's, `NAME ROOT COUNT`
    for each complete code zlib built a table for; and how many do not
    give the root and entries zlib used.  `owed` is (name, root, used)
    of each, in order."""
    problems = []
    wrong = 0
    for row, (name, root, used) in zip(
            [r for r, _ in named(rows, [o[0] for o in owed], problems)], owed):
        f = row.split(" ")
        if len(f) != 3 or not f[1].isdigit() or not f[2].isdigit():
            problems.append(f"{name}: not a reckoning's row")
            continue
        wrong += (f[1], f[2]) != (root, used)
    return problems, wrong


def differing(a, b):
    """How many rows of two answers of one length are not the same."""
    assert len(a) == len(b)
    return sum(1 for x, y in zip(a, b) if x != y)


def spoiled(zlib, zwork, decoded, reckoned, lists, built, whole, holes, owed):
    """Answers that are not answers, made from ones that are: (what was
    done, whether the check refuses it)."""
    names = [l[0] for l in lists]
    out = []

    def table(what, rows):
        out.append((f"a table's rows, {what}", bool(table_problems(rows, names))
                    and bool(table_problems(rows, names, entries=False))))

    def decode(what, rows):
        out.append((f"decode rows, {what}",
                    bool(decode_problems(rows, built, whole, holes)[0])))

    def reckon(what, rows):
        out.append((f"reckoning rows, {what}", bool(reckon_problems(rows, owed)[0])))

    def work(what, rows):
        out.append((f"work areas, {what}", bool(work_problems(rows, lists))))

    k = next(i for i, r in enumerate(zlib) if r.split(" ", 2)[1] == "0"
             and int(r.split(" ", 4)[3]) > 1)
    table("one missing", zlib[:k] + zlib[k + 1:])
    table("one twice", zlib[:k + 1] + zlib[k:])
    table("one cut short", zlib[:k] + [zlib[k].rsplit(" ", 1)[0]] + zlib[k + 1:])
    table("one under another name",
          zlib[:k] + ["x" + zlib[k]] + zlib[k + 1:])
    table("none at all", [])

    decode("every result taken out", [r.split(" ", 1)[0] for r in decoded])
    decode("one missing", decoded[1:])
    decode("the last missing", decoded[:-1])
    decode("one twice", decoded[:1] + decoded)
    decode("one cut short", [decoded[0].rsplit(" ", 2)[0]] + decoded[1:])
    decode("a word changed",
           [decoded[0].replace(" differ ", " symbol ")] + decoded[1:])
    f = decoded[0].split(" ")
    f[2] = str(int(f[2]) + 1)
    decode("a draw too many", [" ".join(f)] + decoded[1:])
    f = decoded[0].split(" ")
    f[16] = str(int(f[16]) + 1)
    decode("a place not written too many", [" ".join(f)] + decoded[1:])
    decode("none at all", [])

    name, root, used = owed[0]
    reckon("a wrong one and then the right one for the same list",
           [f"{name} {root} {int(used) + 1}"] + reckoned)
    reckon("one missing", reckoned[1:])
    reckon("one cut short", [reckoned[0].rsplit(" ", 1)[0]] + reckoned[1:])
    reckon("none at all", [])

    work("one missing", zwork[1:])
    work("one twice", zwork[:1] + zwork)
    j = next(i for i, r in enumerate(zwork) if r.count(",") > 1)
    work("one cut short", zwork[:j] + [zwork[j].rsplit(",", 1)[0]] + zwork[j + 1:])
    work("none at all", [])
    return out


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
    path = args.out / "lists.txt"
    with open(path, "w") as to:
        subprocess.run([sys.executable, "-B", str(here / "gen.py"),
                        str(args.lists)], stdout=to, check=True)
    lists = read_lists(path)
    names = [l[0] for l in lists]
    count = len(lists)
    if len(set(names)) != count:
        fail("two lists have one name")
        return 1
    model = str(args.programs / "right" / "model")

    zlib = lines_of([args.zlib, "table"], path, "zlib")
    zwork = lines_of([args.zlib, "work"], path, "zlib, for the work area")
    (args.out / "zlib.txt").write_text("\n".join(zlib) + "\n")
    problems = table_problems(zlib, names) + work_problems(zwork, lists)
    if problems:
        fail(f"zlib's answers are not answers: {some(problems)}")
        print(f"test: FAILED, {len(BAD)} errors")
        return 1
    returned = {}
    entries = subs = 0
    largest = {}
    built, holes, owed = [], {}, []
    whole = {l[0] for l in lists if is_complete(l[3])}
    apart = {}
    for row, (name, ty, bits, lens) in zip(zlib, lists):
        f = row.split(" ", 4)
        returned[f[1]] = returned.get(f[1], 0) + 1
        why = beyond(ty, bits, lens)
        if why:
            apart.setdefault(why, {})
            apart[why][f[1]] = apart[why].get(f[1], 0) + 1
        if f[1] == "0":
            built.append(name)
            tail = f[4] if len(f) == 5 else ""
            holes[name] = sum(1 for e in tail.split(" ") if e == "-")
            entries += int(f[3])
            subs += int(f[3]) > 1 << int(f[2])
            largest[ty] = max(largest.get(ty, 0), int(f[3]))
            if name in whole:
                owed.append((name, f[2], f[3]))
    print(f"test: {count} lists; zlib returned "
          + ", ".join(f"{k} for {v}" for k, v in sorted(returned.items()))
          + f"; {subs} tables with sub-tables; {entries} entries in all; "
          + "the largest table "
          + ", ".join(f"{v} for {k}" for k, v in sorted(largest.items())))
    print(f"test: {sum(sum(v.values()) for v in apart.values())} of the lists "
          "are ones inflate's own calls do not pass, kept as tests of the "
          "builder: "
          + "; ".join(f"{sum(v.values())} with {why} (zlib returned "
                      + ", ".join(f"{k} for {n}" for k, n in sorted(v.items())) + ")"
                      for why, v in sorted(apart.items())))

    # the model against zlib
    tables = lines_of([model, "table"], path, "the model")
    (args.out / "model.txt").write_text("\n".join(tables) + "\n")
    problems = table_problems(tables, names)
    if problems:
        fail(f"the model's tables are not answers: {some(problems)}")
    elif differing(zlib, tables):
        fail(f"the model's table is not zlib's on {differing(zlib, tables)} lists")
    else:
        print(f"test: tables: the model's is zlib's on all {count} lists")

    decoded = lines_of([model, "decode"], path, "the model, decoding")
    problems, total = decode_problems(decoded, built, whole, holes)
    if problems or not built:
        fail(f"decode: {some(problems)}")
    else:
        print(f"test: decode: {len(decoded)} tables, a full row for each; "
              f"of the {DRAWS * len(decoded)} bit strings "
              f"drawn, {total['symbol']} read a symbol, "
              f"{total['short']} want more bits, "
              f"{total['marked']} come to the mark of a bad code, "
              f"{total['more']} are bad where the table wants "
              "more; none differs, none comes to a place not written, "
              "and every code gives its symbol's entry")

    work = lines_of([model, "sort"], path, "the model, sorting")
    problems = work_problems(work, lists)
    if problems:
        fail(f"the model's work areas are not answers: {some(problems)}")
    elif differing(zwork, work):
        fail(f"the work area is not zlib's on {differing(zwork, work)} lists")
    else:
        print(f"test: sort: the work area is zlib's on all {len(zwork)} "
              "lists")

    reckoned = lines_of([model, "reckon"], path, "the model, reckoning")
    problems, wrong = reckon_problems(reckoned, owed)
    with_subs = sum(1 for _, root, used in owed if int(used) > 1 << int(root))
    if problems or wrong or not owed:
        fail(f"the reckoning is not what zlib used on {wrong} of {len(owed)}"
             f"{': ' + some(problems) if problems else ''}")
    else:
        print(f"test: reckon: the count is the entries zlib used on all "
              f"{len(owed)} complete codes, {with_subs} of them with sub-tables")
    if BAD:
        print(f"test: FAILED, {len(BAD)} errors")
        return 1

    # each wrong version has to be told from zlib, by an answer
    told = 0
    if not args.wrong:
        fail("no wrong version was given")
    for name in args.wrong:
        program = str(args.programs / name / "model")
        if name.startswith("sort-"):
            rows = lines_of([program, "sort"], path, name)
            problems = work_problems(rows, lists)
            n = 0 if problems else differing(zwork, rows)
        else:
            rows = lines_of([program, "table"], path, name)
            problems = table_problems(rows, names, entries=False)
            n = 0 if problems else differing(zlib, rows)
        if problems:
            fail(f"the wrong version {name} did not answer: {some(problems)}")
        elif n == 0:
            fail(f"the wrong version {name} is not told from zlib")
        else:
            told += 1
            print(f"test: wrong version {name}: told from zlib on {n} lists")

    # each comparison has to refuse an answer made wrong, an answer all
    # the same
    refused = 0
    for how in ("entry", "used", "root"):
        rows = lines_of([model, "table", how], path, how)
        problems = table_problems(rows, names)
        if problems:
            fail(f"a table made wrong ({how}) is not an answer: {some(problems)}")
        elif differing(zlib, rows) == 0:
            fail(f"a table made wrong ({how}) is not refused")
        else:
            refused += 1
    rows = lines_of([model, "decode", "entry"], path, "entry")
    problems, total = decode_problems(rows, built, whole, holes, clean=False)
    if problems:
        fail(f"the decode check of a table made wrong is not an answer: {some(problems)}")
    elif not total["codeswrong"]:
        fail("a table made wrong is not refused by the decode check")
    elif not decode_problems(rows, built, whole, holes)[0]:
        fail("a decode row that counts a wrong code is taken as clean")
    else:
        refused += 1
    for how in ("swap", "short", "spill"):
        rows = lines_of([model, "sort", how], path, how)
        problems = work_problems(rows, lists)
        if problems:
            fail(f"a work area made wrong ({how}) is not an answer: {some(problems)}")
        elif differing(zwork, rows) == 0:
            fail(f"a work area made wrong ({how}) is not refused")
        else:
            refused += 1
    problems, wrong = reckon_problems(
        lines_of([model, "reckon", "more"], path, "more"), owed)
    if problems:
        fail(f"a count made wrong is not an answer: {some(problems)}")
    elif wrong != len(owed):
        fail("a count made wrong is not refused")
    else:
        refused += 1

    # answers that are not answers have to be refused as such
    tried = spoiled(zlib, zwork, decoded, reckoned, lists, built, whole, holes, owed)
    for what, caught in tried:
        if not caught:
            fail(f"spoiled and taken all the same: {what}")
    if BAD:
        print(f"test: FAILED, {len(BAD)} errors")
        return 1
    print(f"test: all {told} wrong versions are told from zlib, all "
          f"{refused} answers made wrong are refused, and all {len(tried)} "
          "spoiled answers are refused as no answers")
    print("test: passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
