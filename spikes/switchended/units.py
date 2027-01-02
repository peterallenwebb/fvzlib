#!/usr/bin/env python3
"""Check that the count of zlib's switches names every file translated.

InZlib.v counts the switches of each program that ../forwardjumps
translates, by name.  A file translated there and not named here would be
left uncounted, and nothing else would say so.  This compares the two:
every *_clight.v of the directory has to be counted in the file, and the
file may count no other.

A file is counted where the statement of an example, lemma or theorem
applies `census` to NAME_clight.prog, alone or in a list given to
`flat_map census`.  A name in a comment, or anywhere else in the file,
does not count.  Each file has to be counted once.

Usage: units.py DIRECTORY FILE
       Run after the directory's files are translated.
       units.py --self-test DIRECTORY FILE
       Checks that changed copies of FILE are refused, each for its reason.
"""
import pathlib
import re
import sys

STATED = re.compile(r"(?:Example|Lemma|Theorem)\s")
ONE = re.compile(r"(?<!flat_map\s)\bcensus\s+(\w+_clight)\.prog\b")
LIST = re.compile(r"\bflat_map\s+census\s+\[([^\]]*)\]")
ITEM = re.compile(r"\s*(\w+_clight)\.prog\s*")


def code(text):
    """The text with comments taken out.  Comments nest."""
    out, depth, i = [], 0, 0
    while i < len(text):
        two = text[i:i + 2]
        if two == "(*":
            depth += 1
            i += 2
        elif two == "*)" and depth:
            depth -= 1
            i += 2
        else:
            if depth == 0:
                out.append(text[i])
            i += 1
    return "".join(out)


def counted_in(text):
    """The files that the statements of a text count, with repeats."""
    names = []
    for sentence in re.split(r"\.(?:\s+|$)", code(text)):
        sentence = " ".join(sentence.split())
        if not STATED.match(sentence):
            continue
        names += ONE.findall(sentence)
        for inside in LIST.findall(sentence):
            for item in inside.split(";"):
                found = ITEM.fullmatch(item)
                if found:
                    names.append(found.group(1))
    return names


def compare(where, count, text, say=print):
    """Compare the files translated with the files a text counts."""
    translated = {p.stem for p in where.glob("*_clight.v")}
    names = counted_in(text)
    counted = set(names)
    if not translated:
        say(f"units: ERROR no translated file in {where}")
        return 1
    wrong = False
    for name in sorted(translated - counted):
        wrong = True
        say(f"units: ERROR {name} is translated and no statement of "
              f"{count.name} counts it")
    for name in sorted(counted - translated):
        wrong = True
        say(f"units: ERROR {count.name} counts {name}, which is not "
              f"translated in {where}")
    for name in sorted(n for n in counted if names.count(n) > 1):
        wrong = True
        say(f"units: ERROR {count.name} counts {name} more than once")
    if wrong:
        return 1
    say(f"units: {count.name} counts all {len(translated)} files "
        f"translated in {where}")
    return 0


def self_test(where, count):
    """Changed copies of the file, each of which has to be refused."""
    text = count.read_text()
    ends = re.findall(r"; (\w+_clight)\.prog\]", code(text))
    if len(ends) != 1 or text.count(f"; {ends[0]}.prog]") != 1:
        print(f"units: ERROR self-test: {count.name} does not hold one "
              f"list of files")
        return 1
    last = ends[0]
    listed = f"; {last}.prog]"
    left_out = text.replace(listed, "]")
    cases = [
        ("a file left out", left_out, "no statement of"),
        ("a file left out, and named in a comment",
         left_out + f"\n(* {last}.prog *)\n", "no statement of"),
        ("a file left out, and counted in a comment",
         left_out + f"\n(* Example spare : census {last}.prog = []. *)\n",
         "no statement of"),
        ("a file left out, and counted in a definition",
         left_out + f"\nDefinition spare := census {last}.prog.\n",
         "no statement of"),
        ("a file counted twice",
         text.replace(listed, f"; {last}.prog; {last}.prog]"),
         "more than once"),
        ("a file counted that is not translated",
         text.replace(listed, f"; {last}.prog; nosuch_clight.prog]"),
         "which is not translated"),
    ]
    wrong = 0
    for what, changed, expected in cases:
        said = []
        status = compare(where, count, changed, said.append)
        if status == 0 or expected not in "\n".join(said):
            wrong += 1
            print(f"units: ERROR self-test: {what}: "
                  + ("taken" if status == 0 else "refused otherwise"))
    print(f"units: self-test: {len(cases) - wrong} of {len(cases)} changed "
          f"copies refused as they should be")
    return 1 if wrong else 0


def main():
    args = sys.argv[1:]
    test = args[:1] == ["--self-test"]
    where, count = (pathlib.Path(a) for a in args[test:])
    if test:
        return self_test(where, count)
    return compare(where, count, count.read_text())


if __name__ == "__main__":
    sys.exit(main())
