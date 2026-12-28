"""Run uncompress2 as a program over the function against zlib's
uncompress2, case by case.

A case is a source, a destination's room, and which request for
memory the allocator refuses, if any.  For each, zlib's uncompress2 and
the program each give a result, the two lengths after, how many
requests for memory were made, what was given back and in what order,
and the destination's bytes after.  All of it has to be the same.

The sources are made from the differential test's inputs, raw streams
and zlib streams: each whole; cut short by one, four and five bytes and
somewhere else; its first two bytes and its first byte; nothing; with a
byte after it; and with one byte changed.  A raw stream is no zlib
stream, so those are sources uncompress2 refuses.  The rooms are none,
one byte, two, and around the length of the data: a byte too few, just
enough, a byte more and 64 more.  The first request for memory, which
is for the state, is refused for each source whole; the second, which
is for the window, for each source whole and cut short.

Each wrong version of the program has to differ from zlib somewhere: a
trial that could not tell them would not be telling the program from
zlib either.

Usage: utrial.py --zlib PROGRAM --model PROGRAM --raw FILE --wrapped FILE
                 --out DIRECTORY [--share N] [--longest BYTES]
                 [--wrong NAME=PROGRAM ...]
"""
import argparse
import collections
import concurrent.futures
import os
import pathlib
import random
import subprocess
import sys
import zlib

# Sources that every run has, whatever share of the inputs it takes.
ALWAYS = [
    ("always_aa", "789c4b4c0400012500c3"),
    ("always_aa_wrong_check", "789c4b4c0400012500c4"),
    ("always_dictionary", "78bb0102030400"),
    ("always_stored", "789c010300fcff616263024d0127"),
    ("always_no_header", "00004b"),
    ("always_copy", "789c73c40600583d0556"),
]


def read(path, share, longest):
    out = []
    for line in pathlib.Path(path).read_text().splitlines()[::share]:
        words = line.split()
        if len(words) == 2 and (words[1] == "-" or len(words[1]) <= 2 * longest):
            out.append((words[0], "" if words[1] == "-" else words[1]))
    return out


def run(program, text):
    done = subprocess.run([str(pathlib.Path(program).resolve())], input=text,
                          capture_output=True, text=True)
    if done.returncode != 0:
        sys.exit(f"utrial: ERROR {program} stopped: {done.stderr[-400:]}")
    return done.stdout.splitlines()


def in_parts(program, lines, parts):
    size = max(1, (len(lines) + parts - 1) // parts)
    chunks = ["\n".join(lines[i:i + size]) + "\n"
              for i in range(0, len(lines), size)]
    with concurrent.futures.ThreadPoolExecutor(max_workers=parts) as pool:
        out = []
        for part in pool.map(lambda text: run(program, text), chunks):
            out += part
    return out


def data_length(digits):
    """How much data the source gives, to choose the rooms by.  Python's
    own zlib is asked, and nothing is concluded from its answer."""
    reader = zlib.decompressobj()
    try:
        return len(reader.decompress(bytes.fromhex(digits)))
    except zlib.error:
        return 0


def cases_for(kind, name, digits, rng):
    n = len(digits) // 2
    sources = [("whole", digits)]
    for less in (1, 4, 5):
        if n >= less:
            sources.append((f"less{less}", digits[:2 * (n - less)]))
    if n > 2:
        sources.append(("two", digits[:4]))
        cut = rng.randrange(1, n)
        sources.append((f"cut{cut}", digits[:2 * cut]))
    if n > 1:
        sources.append(("one", digits[:2]))
    if n > 0:
        sources.append(("none", ""))
        at = rng.randrange(n)
        byte = int(digits[2 * at:2 * at + 2], 16) ^ rng.randrange(1, 256)
        sources.append((f"changed{at}",
                        digits[:2 * at] + f"{byte:02x}" + digits[2 * at + 2:]))
    sources.append(("more", digits + "00"))
    length = data_length(digits)
    rooms = sorted({0, 1, 2, max(0, length - 1), length, length + 1,
                    length + 64})
    out = [f"{kind}/{name}/{what}/{room} {source or '-'} {room} 0"
           for what, source in sources for room in rooms]
    for what, source in sources:
        refusals = ((1, 2) if what == "whole"
                    else (2,) if what.startswith(("less", "cut")) else ())
        for refuse in refusals:
            out += [f"{kind}/{name}/{what}/{room}/m{refuse} {source or '-'} "
                    f"{room} {refuse}" for room in rooms]
    return out


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--zlib", type=pathlib.Path, required=True)
    parser.add_argument("--model", type=pathlib.Path, required=True)
    parser.add_argument("--out", type=pathlib.Path, required=True)
    parser.add_argument("--raw", type=pathlib.Path, required=True)
    parser.add_argument("--wrapped", type=pathlib.Path, required=True)
    parser.add_argument("--share", type=int, default=1)
    parser.add_argument("--longest", type=int, default=3000)
    parser.add_argument("--wrong", action="append", default=[])
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    parts = os.cpu_count() or 4

    inputs = [("raw", n, d) for n, d in read(args.raw, args.share, args.longest)]
    inputs += [("zlib", n, d)
               for n, d in read(args.wrapped, args.share, args.longest)]
    have = {digits for _, _, digits in inputs}
    inputs += [("zlib", name, digits) for name, digits in ALWAYS
               if digits not in have]

    cases = []
    for kind, name, digits in inputs:
        cases += cases_for(kind, name, digits, random.Random(f"{kind}/{name}"))
    (args.out / "ucases.txt").write_text("\n".join(cases) + "\n")

    theirs = in_parts(args.zlib, cases, parts)
    ours = in_parts(args.model, cases, parts)
    (args.out / "uzlib.txt").write_text("\n".join(theirs) + "\n")
    (args.out / "umodel.txt").write_text("\n".join(ours) + "\n")
    if len(theirs) != len(cases) or len(ours) != len(cases):
        sys.exit("utrial: ERROR a program did not answer every case")
    for case, a, b in zip(cases, theirs, ours):
        name = case.split()[0]
        if a.split()[:1] != [name] or b.split()[:1] != [name]:
            sys.exit(f"utrial: ERROR an answer is not the case's: {name}")

    different = 0
    count = collections.Counter()
    for case, a, b in zip(cases, theirs, ours):
        if a != b:
            different += 1
            if different <= 5:
                print(f"utrial: DIFFERENT {case[:200]}\n  zlib:  {a[:300]}\n"
                      f"  model: {b[:300]}")
        _, result, dest_len, source_len, requests, back, _ = a.split()
        room = int(case.split()[2])
        refuse = case.split()[3]
        count[f"requests for memory: {requests}"] += 1
        count[f"given back: {back}"] += 1
        if refuse != "0":
            count[f"cases with request {refuse} to be refused"] += 1
        if result == "-4":
            count[f"memory refused at request {requests}"] += 1
        given = 0 if case.split()[1] == "-" else len(case.split()[1]) // 2
        count[f"result {result}"] += 1
        if result == "-5" and dest_len != "0":
            count["a buffer error with data written"] += 1
        if result == "-3" and dest_len != "0":
            count["a data error with data written"] += 1
        if result == "0" and int(source_len) < given:
            count["Z_OK with source left"] += 1
        if result == "0" and int(dest_len) == room:
            count["Z_OK with the room just enough"] += 1
        if room == 0:
            count["no room"] += 1
    print(f"utrial: {len(inputs)} inputs: "
          f"{sum(1 for i in inputs if i[0] == 'raw')} raw, "
          f"{sum(1 for i in inputs if i[0] == 'zlib')} zlib; "
          f"the longest {max(len(i[2]) // 2 for i in inputs)} bytes")
    print(f"utrial: {len(cases)} cases")
    for key in sorted(count):
        print(f"utrial:   {key}: {count[key]}")
    # Each kind of answer has to come up, or the trial says less than it
    # seems to.
    for key in ("result 0", "result -3", "result -5",
                "a buffer error with data written",
                "a data error with data written", "Z_OK with source left",
                "Z_OK with the room just enough", "no room",
                "result -4", "requests for memory: 1",
                "requests for memory: 2", "given back: -", "given back: S",
                "given back: WS", "memory refused at request 1",
                "memory refused at request 2"):
        if count[key] == 0:
            sys.exit(f"utrial: ERROR no case of: {key}")

    told = 0
    for word in args.wrong:
        name, program = word.split("=", 1)
        wrong = in_parts(program, cases, parts)
        if len(wrong) != len(cases):
            sys.exit(f"utrial: ERROR the wrong version {name} did not answer "
                     "every case")
        differs = sum(1 for a, b in zip(theirs, wrong) if a != b)
        if differs == 0:
            print(f"utrial: ERROR the wrong version {name} is not told from "
                  "zlib")
        else:
            told += 1
            print(f"utrial: the wrong version {name} differs from zlib in "
                  f"{differs} cases")
    if told != len(args.wrong):
        sys.exit("utrial: FAILED: a wrong version is not told from zlib")
    if different:
        sys.exit(f"utrial: FAILED: {different} cases differ")
    print(f"utrial: passed: {len(cases)} cases of uncompress2 on "
          f"{len(inputs)} inputs, none different from zlib; "
          f"{told} wrong versions each told from zlib")


if __name__ == "__main__":
    main()
