#!/usr/bin/env python3
"""Check the kept record of the campaigns, in tests/campaign.

A campaign is a run of tools/campaign.py.  It is not part of the build,
and it writes under build/, which is not tracked and which `make clean`
removes.  What the record cites of a run is therefore kept in
tests/campaign:

  report-DATE.txt          the report of a run, as the run wrote it.  DATE
                           is the day the run ended.
  differences-deflate.txt  the inputs on which zlib and the decoder of the
  differences-zlib.txt     RFCs' reading differed, each with the known
                           difference that accounts for it, how the input
                           was made, what was answered, and its bytes.

The runs kept are runs of the same inputs, so there is one pair of files
of differences for all of them.

This checks that

  * the reports say the same in every line but four: the line that counts
    the processes, the program's SHA-256, and in two lines the time;
  * each report says that no input stopped a program of zlib's side, that
    zlib and the decoder of zlib's reading differed on none, that no
    difference from the RFCs' reading was left unaccounted for, and that
    nothing else went wrong that a report counts;
  * the files of differences are in the order the runner writes, name no
    input twice, and hold bytes that can be read;
  * for each known difference, the files hold as many inputs as each
    report counts, and in all as many as the report says differ.

It also says whether one of the reports is of the program that the last
`make differential` extracted.  If none is, the decoders have changed
since the last campaign.  That is said and is not a failure: a campaign
takes hours, and the build cannot make one.

It reads text only.  It runs no zlib and no decoder, so it does not show
that an input in the files still differs as the file says.  It shows
that the kept files agree with one another.  tools/check_campaign_inputs.py
is the check that runs the inputs.

Usage: tools/check_campaign.py
"""
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
KEPT = ROOT / "tests" / "campaign"
BUILT = ROOT / "build" / "differential.txt"
KINDS = ("deflate", "zlib")
DIFFER = "zlib and the decoder of the RFCs' reading differ"
ACCOUNTED = "accounted for by "
UNKNOWN = "accounted for by no known difference"
# What must be counted, and counted as none.
NONE = {
    "deflate": ["zlib and puff decode differently"],
    "zlib": ["inflate and uncompress answer differently"],
    "both": [UNKNOWN,
             "zlib and the decoder of zlib's reading differ",
             "zlib decodes a continuation of what the decoder calls invalid",
             "stop a program of zlib's side",
             "the three builds answer differently",
             "the two ways of calling inflate answer differently",
             "the decoders did not finish in time",
             "not given to the decoders, for too much data"],
}
STOPS = ("inputs that stop a program of zlib's side, by a crash or a report "
         "from a checker: ")


class Failed(Exception):
    pass


def report_of(name, text):
    """A report: its program, what it says of the inputs, its counts for
    each kind, and its lines with what may differ between runs left out."""
    program, inputs, stops = None, None, None
    counts, kind, alike = {k: {} for k in KINDS}, None, []
    for line in text.splitlines():
        m = re.fullmatch(r"the extracted program's SHA-256 is ([0-9a-f]{64})"
                         r", as in build/differential\.txt", line)
        if m:
            program = m.group(1)
            continue
        if line.startswith("seed ") or line.startswith("time: "):
            alike.append(line.split(":")[0] if line.startswith("seed ")
                         else "time")
            continue
        m = re.fullmatch(r"inputs: (\d+), of which (\d+) have different "
                         r"bytes, in \d+ seconds", line)
        if m:
            inputs = (f"{m.group(1)} inputs, of which {m.group(2)} have "
                      f"different bytes")
            alike.append(inputs)
            continue
        alike.append(line)
        if line.startswith(STOPS):
            stops = line[len(STOPS):]
        m = re.fullmatch(r"(deflate|zlib): \d+ inputs, .*", line)
        if m:
            kind = m.group(1)
            continue
        m = re.fullmatch(r"\s+(\d+) (.+)", line)
        if m and kind:
            if m.group(2) in counts[kind]:
                raise Failed(f"{name}: {kind} counts twice: {m.group(2)}")
            counts[kind][m.group(2)] = int(m.group(1))
    if program is None or inputs is None:
        raise Failed(f"{name}: no line with the program's SHA-256, or none "
                     f"with the number of inputs")
    if stops != "0":
        raise Failed(f"{name}: it does not say that no input stopped a "
                     f"program of zlib's side")
    for kind in KINDS:
        for what in NONE[kind] + NONE["both"]:
            if counts[kind].get(what) != 0:
                raise Failed(f"{name}: for {kind} it does not count as "
                             f"none: {what}")
        if DIFFER not in counts[kind]:
            raise Failed(f"{name}: for {kind} it does not count: {DIFFER}")
    return {"program": program, "inputs": inputs, "counts": counts,
            "alike": alike}


def place(name, kind, where):
    m = re.fullmatch(re.escape(kind[0]) + r"(\d+)_(\d+)", name)
    if not m:
        raise Failed(f"{where}: {name} is not the name of an input of "
                     f"{kind}")
    return int(m.group(1)), int(m.group(2))


def differences_of(name, kind, text):
    """The inputs of a file of differences, counted by the known
    difference that accounts for each."""
    lines = text.split("\n")
    if lines[-1] != "" or (len(lines) - 1) % 4:
        raise Failed(f"{name}: it is not four lines for each input")
    found, before = {}, None
    for at in range(0, len(lines) - 1, 4):
        what, made, said, data = lines[at:at + 4]
        where = f"{name}, line {at + 1}"
        m = re.fullmatch(r"  (\w+): (.+)", made)
        if (not what.startswith(ACCOUNTED) or what == UNKNOWN or not m
                or not re.fullmatch(r"  \S.*", said)):
            raise Failed(f"{where}: not an input with the known difference "
                         f"that accounts for it")
        if not re.fullmatch(r"  (?:[0-9a-f]{2})+", data):
            raise Failed(f"{where}: the bytes of the input cannot be read")
        here = (what,) + place(m.group(1), kind, where)
        if before is not None and here <= before:
            raise Failed(f"{where}: {m.group(1)} is out of order, or is "
                         f"there twice")
        before = here
        found[what] = found.get(what, 0) + 1
    names = [lines[at + 1].split(":")[0] for at in range(0, len(lines) - 1, 4)]
    if len(set(names)) != len(names):
        raise Failed(f"{name}: an input is there twice")
    return found


def compare(reports, differences):
    """Fail unless the reports agree with one another and with the files
    of differences."""
    names = sorted(reports)
    first = reports[names[0]]
    for name in names[1:]:
        if reports[name]["alike"] != first["alike"]:
            raise Failed(f"{name} and {names[0]} differ in more than the "
                         f"processes, the program and the time")
    for name in names:
        for kind in KINDS:
            counts = reports[name]["counts"][kind]
            listed = {what: n for what, n in counts.items()
                      if what.startswith(ACCOUNTED) and n}
            if listed != differences[kind]:
                raise Failed(f"{name} and differences-{kind}.txt do not "
                             f"count the same inputs for each known "
                             f"difference")
            if sum(listed.values()) != counts[DIFFER]:
                raise Failed(f"{name}: for {kind} the inputs accounted for "
                             f"are not as many as those that differ")


GOOD_REPORT = """seed 1: 1 shards of 2000 inputs, 8 processes at a time
the extracted program's SHA-256 is %s, as in build/differential.txt
inputs: 2000, of which 2000 have different bytes, in 9 seconds
inputs that stop a program of zlib's side, by a crash or a report from a checker: 0
deflate: 1000 inputs, 9 bytes, 1000 given to the decoders
          2 accounted for by R2 alone
          0 accounted for by no known difference
          0 not given to the decoders, for too much data
          0 stop a program of zlib's side
          0 the decoders did not finish in time
          0 the three builds answer differently
          0 the two ways of calling inflate answer differently
          0 zlib and puff decode differently
          2 zlib and the decoder of the RFCs' reading differ
          0 zlib and the decoder of zlib's reading differ
          0 zlib decodes a continuation of what the decoder calls invalid
zlib: 1000 inputs, 9 bytes, 1000 given to the decoders
          0 accounted for by no known difference
          0 inflate and uncompress answer differently
          0 not given to the decoders, for too much data
          0 stop a program of zlib's side
          0 the decoders did not finish in time
          0 the three builds answer differently
          0 the two ways of calling inflate answer differently
          0 zlib and the decoder of the RFCs' reading differ
          0 zlib and the decoder of zlib's reading differ
          0 zlib decodes a continuation of what the decoder calls invalid
time: 9 seconds; in programs of zlib's side 1 processor seconds, in the decoders 2
"""
GOOD_DIFFERENCES = ("accounted for by R2 alone\n  d0_7: a~flip\n"
                    "  zlib decoded, the decoder invalid\n  00ff\n"
                    "accounted for by R2 alone\n  d0_12: b~set\n"
                    "  zlib decoded, the decoder invalid\n  01\n")


def self_test():
    """Records that are wrong must be refused, and one that is right must
    not.  Return the number of wrong ones tried."""
    def judge(one, other, deflate):
        reports = {"a": report_of("a", one), "b": report_of("b", other)}
        compare(reports, {"deflate": differences_of("d", "deflate", deflate),
                          "zlib": differences_of("z", "zlib", "")})

    good, again = GOOD_REPORT % ("0" * 64), GOOD_REPORT % ("1" * 64)
    again = again.replace("in 9 seconds", "in 5 seconds").replace(
        "8 processes", "16 processes")
    try:
        judge(good, again, GOOD_DIFFERENCES)
    except Failed as e:
        raise SystemExit(f"campaign record: ERROR self-test: a good "
                         f"record is refused: {e}")
    entries = GOOD_DIFFERENCES.split("accounted")
    bad = [
        (good, again.replace("2000 have", "1999 have"), GOOD_DIFFERENCES),
        (good, again.replace("          2 zlib and the decoder of the RFCs'",
                             "          3 zlib and the decoder of the RFCs'"),
         GOOD_DIFFERENCES),
        (good.replace("checker: 0", "checker: 1"), again, GOOD_DIFFERENCES),
        (good.replace("0 zlib and the decoder of zlib's", "1 zlib and the "
                      "decoder of zlib's", 1), again, GOOD_DIFFERENCES),
        (good.replace("          0 zlib and puff decode differently\n", ""),
         again, GOOD_DIFFERENCES),
        (good, again, "accounted" + entries[1]),
        (good, again, "accounted" + entries[2] + "accounted" + entries[1]),
        (good, again, "accounted" + entries[1] + "accounted" + entries[1]),
        (good, again, GOOD_DIFFERENCES.replace("00ff", "00f")),
        (good, again, GOOD_DIFFERENCES.replace("d0_7", "z0_7")),
        (good, again, GOOD_DIFFERENCES.replace("R2 alone", "R4 alone")),
    ]
    for one, other, deflate in bad:
        try:
            judge(one, other, deflate)
        except Failed:
            continue
        raise SystemExit("campaign record: ERROR self-test: a wrong "
                         "record is not refused")
    return len(bad)


def main():
    ways = self_test()
    try:
        reports = {p.name: report_of(p.name, p.read_text())
                   for p in sorted(KEPT.glob("report-*.txt"))}
        if not reports:
            raise Failed("no report in tests/campaign")
        differences = {}
        for kind in KINDS:
            path = KEPT / f"differences-{kind}.txt"
            if not path.exists():
                raise Failed(f"no {path.name} in tests/campaign")
            differences[kind] = differences_of(path.name, kind,
                                               path.read_text())
        compare(reports, differences)
    except Failed as e:
        print(f"campaign record: ERROR {e}")
        return 1

    def say(line):
        print(f"campaign record: {line}")

    one = next(iter(reports.values()))
    say(f"{len(reports)} reports kept, each of {one['inputs']}; they say "
        f"the same in every line but the processes, the program and the "
        f"time")
    say("each says that no input stopped a program of zlib's side, that "
        "zlib and the decoder of zlib's reading differed on none, and that "
        "no difference was left unaccounted for")
    for kind in KINDS:
        by = ", ".join(f"{n} {what[len(ACCOUNTED):]}"
                       for what, n in sorted(differences[kind].items()))
        say(f"{kind}: {sum(differences[kind].values())} inputs behind the "
            f"differences are kept, as many as each report counts: {by}")
    say(f"self-test: a record that is wrong is refused in each of {ways} "
        f"ways")
    built = None
    if BUILT.exists():
        m = re.search(r"the program's SHA-256 is ([0-9a-f]{64})",
                      BUILT.read_text())
        built = m.group(1) if m else None
    if built is None:
        say("NOTE there is no extracted program to compare with; run `make "
            "differential` first")
    else:
        of_it = [name for name, r in reports.items()
                 if r["program"] == built]
        if of_it:
            say(f"{of_it[-1]} is of the program that the last `make "
                f"differential` extracted, {built[:12]}")
        else:
            say(f"NOTE no report kept is of the program that the last `make "
                f"differential` extracted, {built[:12]}: the decoders have "
                f"changed since the last campaign")
    return 0


if __name__ == "__main__":
    sys.exit(main())
